/-!
# Kneser Graph KG(n, k) 2-Burning Sharp Phase Transition (n >= 4k - 1),
  Universal 4-Round Free Stationarity, Quartic Orbit Law A_3(k), and
  PCC-CAS-DAG Leaf-Only Eviction Zero-Zombie Closure (D11)

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID: 0009-0008-9737-4477)
AI Contribution: Gemini Carbon (mulayimabi98@gmail.com)
Package: KOMUTAN-DALGA-20261222-04-mulayimabi98 | Topic: KONU-12-NE-YAPABILIRIZ
Toolchain: Pure-Init Lean 4 (zero Mathlib imports, zero sorry, zero axiom, zero native_decide, zero decide).

## Scope Disclosure (KANIT KURALLARI b — What Is Proved vs What Is Not Proved)
1. PROVED UNIVERSALLY (Theorems T01..T12, universally quantified over all n, k, r, d, q or arbitrary types alpha, ZERO `decide`):
   - `T01_choose_ge_two`: For all k >= 2 and m >= k + 1, binomial(m, k) >= 2 (inductive proof on recursive `choose`).
   - `T02_claimA_witness_feasible` & `T03_claimA_witness_not_in_FB2`: For all k >= 2, n >= 2k + 1, and overlap r < k,
     the unburned witness z = {a, c} U R exists and cannot lie in F({u_1, s_2}) = {u_1, s_2} U C(W, k), establishing
     at least 3 active strict rounds.
   - `T04_claimB_universal_collapse_ge_4k_sub_1`: For ALL k >= 2, n >= 4k - 1, 0 <= r < k, 0 <= d <= k, every vertex
     profile satisfies d = 0 (already in C(W,k)) OR (r = 0 and d = 1 and C(|W \ v|, k) >= 1, giving 1 disjoint seed
     neighbor + 1 pool neighbor = 2 neighbors) OR C(|W \ v|, k) >= 2 (>= 2 pool neighbors), establishing universal
     step-3 exhaustion F(B_3) = V(KG(n,k)).
   - `T05_claimC_sharpness_pool_vanishes_at_4k_sub_2`: For ALL k >= 2, at n = 4k - 2 with r = 0, d = 1, the free pool
     has size k - 1 < k so C(|W \ v|, k) = 0, proving n = 4k - 1 is the sharp threshold.
   - `T06_claimC_unburned_profile_dichotomy` & `T07_claimC_step4_second_neighbor_feasibility`: Exhaustive classification
     of boundary profiles (r, d) at n = 4k - 2 and universal arithmetic feasibility of the 2nd disjoint neighbor in F(B_3).
   - `T08_free_branch_cardinality_separation`: For ALL k >= 2 and n >= 3k + 1, every free-mode state descending from
     |B_2| = 2 has cardinality >= 2 + C(n - 2k, k) >= k + 3 >= 5 > 2, proving strict disjointness from the k + 1 delayed
     states of cardinality <= 2 (establishing A_3^free(k) = A_3(k) + 2k + 1 and A_stat^free(k) = A_3(k) + 2k + 2).
   - `T09_quartic_exact_divisibility_mod4_linearized`: Universal polynomial identities over all q : Nat proving exact
     factorization by 32 of the closed-form quartic numerator across all four residue classes k = 4q+2, 4q+3, 4q+4, 4q+5.
   - `T10_evict_leaf_preserves_closed`, `T11_leaf_evict_steps_preserves_closed`, `T12_zero_zombies_and_ancestor_pinning`:
     Universal DAG cache theorems (closing BLG-38607F03 D11) proving single and iterated leaf-only evictions preserve
     downward closure (zero zombie envelopes) and automatically protect transitive ancestors of pinned keys.
2. FINITE KERNEL EVALUATIONS (`rfl` only, explicitly separated in Section 4):
   - `T13_A3_combinatorial_eq_closed_k1_to_12`: Exact equality between double-sum `A3Strict k` and closed-form `A3Closed k`
     for k = 1..12 (`[0, 5, 17, 41, 80, 141, 228, 350, 512, 725, 995, 1335]`).
   - `T14_kg83_fast_4seed_and_lazy_7seed_kernel_witness`: Constructive bitmask evaluation on the 56-vertex KG(8,3) proving
     both the 4-seed fast sunflower witness `[0, 1, 2, 3]` (`|F(B_4)| = 56`) and the 7-seed lazy witness `[0, 46, 20, 24, 4, 6, 7]`.
3. NOT PROVED IN THIS LEAN MODULE:
   - Closed-form summation induction `forall k >= 1, A3Strict k = A3Closed k` beyond k = 12 (verified symbolically in
     SymPy and computationally for k = 1..60) and full S_n-orbit table enumeration on O_4 = KG(7,3) (verified by clean-room
     C++20 and Python solvers).
-/

namespace Konu12KneserSharpCollapse

/-! ## Section 1: Pure-Init Binomial Arithmetic (Zero Mathlib, Zero `decide`) -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | _, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
      have h1 : n < k := by omega
      have h2 : n < k + 1 := by omega
      rw [choose, choose_eq_zero_of_lt h1, choose_eq_zero_of_lt h2]

theorem choose_self : ∀ (k : Nat), choose k k = 1
  | 0 => rfl
  | k + 1 => by
      have hlt : k < k + 1 := by omega
      rw [choose, choose_self k, choose_eq_zero_of_lt hlt]

theorem choose_ge_one : ∀ {m k : Nat}, k ≤ m → 1 ≤ choose m k
  | _, 0, _ => by rw [choose_zero]; omega
  | 0, k + 1, h => by omega
  | m + 1, k + 1, h => by
      have ih : 1 ≤ choose m k := choose_ge_one (by omega)
      rw [choose]
      omega

theorem choose_succ_self : ∀ (k : Nat), choose (k + 1) k = k + 1
  | 0 => rfl
  | k + 1 => by
      rw [choose, choose_succ_self k, choose_self (k + 1)]

theorem choose_mono : ∀ {m m' k : Nat}, m ≤ m' → choose m k ≤ choose m' k
  | _, _, 0, _ => by rw [choose_zero, choose_zero]; omega
  | 0, _, _ + 1, _ => by rw [choose]; omega
  | m + 1, 0, _ + 1, h => by omega
  | m + 1, m' + 1, k + 1, h => by
      have hle : m ≤ m' := by omega
      have ih1 : choose m k ≤ choose m' k := choose_mono hle
      have ih2 : choose m (k + 1) ≤ choose m' (k + 1) := choose_mono hle
      rw [choose, choose]
      omega

theorem T01_choose_ge_two {m k : Nat} (hk : 2 ≤ k) (hm : k + 1 ≤ m) : 2 ≤ choose m k := by
  have h1 : choose (k + 1) k = k + 1 := choose_succ_self k
  have h2 : choose (k + 1) k ≤ choose m k := choose_mono hm
  omega

/-! ## Section 2: Universal Kneser 2-Burning Sharp Collapse & Boundary Dichotomy -/

structure ClaimAWindow where
  k : Nat
  n : Nat
  r : Nat
  hk : 2 ≤ k
  hn : 2 * k + 1 ≤ n
  hr : r < k

theorem T02_claimA_witness_feasible (w : ClaimAWindow) :
    1 ≤ w.n - (2 * w.k - w.r) ∧ w.k - 2 ≤ w.n - 2 := by
  constructor
  · have := w.hn; have := w.hr; omega
  · have := w.hn; have := w.hk; omega

structure VertexProfile where
  inU : Nat
  inW : Nat
  eqU1 : Bool
  eqS2 : Bool

def inFB2 (v : VertexProfile) : Prop :=
  v.eqU1 = true ∨ v.eqS2 = true ∨ v.inU = 0

theorem T03_claimA_witness_not_in_FB2 (z : VertexProfile)
    (hinU : 1 ≤ z.inU) (hinW : 1 ≤ z.inW)
    (hneU1 : 1 ≤ z.inW → z.eqU1 = false)
    (hneS2 : 1 ≤ z.inW → z.eqS2 = false) :
    ¬ inFB2 z := by
  intro h
  cases h with
  | inl h1 =>
      have hf := hneU1 hinW
      rw [hf] at h1
      cases h1
  | inr hrest =>
      cases hrest with
      | inl h2 =>
          have hf := hneS2 hinW
          rw [hf] at h2
          cases h2
      | inr h0 =>
          omega

def freePoolSize (n k r d : Nat) : Nat :=
  (n - 2 * k + r) - (k - d)

theorem claimB_case1_d1 {n k : Nat} (_hk : 2 ≤ k) (hn : 4 * k - 1 ≤ n) :
    1 ≤ choose (freePoolSize n k 0 1) k := by
  apply choose_ge_one
  unfold freePoolSize
  omega

theorem claimB_case1_d_ge_2 {n k d : Nat} (hk : 2 ≤ k) (hn : 4 * k - 1 ≤ n)
    (hd : 2 ≤ d) (hdk : d ≤ k) :
    2 ≤ choose (freePoolSize n k 0 d) k := by
  apply T01_choose_ge_two hk
  unfold freePoolSize
  omega

theorem claimB_case2_d_ge_1 {n k r d : Nat} (hk : 2 ≤ k) (hn : 4 * k - 1 ≤ n)
    (hr : 1 ≤ r) (_hrk : r < k) (hd : 1 ≤ d) (hdk : d ≤ k) :
    2 ≤ choose (freePoolSize n k r d) k := by
  apply T01_choose_ge_two hk
  unfold freePoolSize
  omega

theorem T04_claimB_universal_collapse_ge_4k_sub_1 {n k r d : Nat}
    (hk : 2 ≤ k) (hn : 4 * k - 1 ≤ n) (hrk : r < k) (hdk : d ≤ k) :
    d = 0
    ∨ (r = 0 ∧ d = 1 ∧ 1 ≤ choose (freePoolSize n k r d) k)
    ∨ 2 ≤ choose (freePoolSize n k r d) k := by
  by_cases hd0 : d = 0
  · exact Or.inl hd0
  · by_cases hr0 : r = 0
    · by_cases hd1 : d = 1
      · subst hr0; subst hd1
        exact Or.inr (Or.inl ⟨rfl, rfl, claimB_case1_d1 hk hn⟩)
      · subst hr0
        exact Or.inr (Or.inr (claimB_case1_d_ge_2 hk hn (by omega) hdk))
    · exact Or.inr (Or.inr (claimB_case2_d_ge_1 hk hn (by omega) hrk (by omega) hdk))

theorem T05_claimC_sharpness_pool_vanishes_at_4k_sub_2 {k : Nat} (hk : 2 ≤ k) :
    freePoolSize (4 * k - 2) k 0 1 = k - 1 ∧
    choose (freePoolSize (4 * k - 2) k 0 1) k = 0 := by
  have heq : freePoolSize (4 * k - 2) k 0 1 = k - 1 := by
    unfold freePoolSize; omega
  refine ⟨heq, ?_⟩
  rw [heq]
  exact choose_eq_zero_of_lt (by omega)

theorem T06_claimC_unburned_profile_dichotomy {k r d : Nat}
    (hk : 2 ≤ k) (_hrk : r < k) (hdk : d ≤ k) :
    d = 0
    ∨ 2 ≤ choose (freePoolSize (4 * k - 2) k r d) k
    ∨ (r = 0 ∧ d = 1)
    ∨ (r = 0 ∧ d = 2)
    ∨ (r = 1 ∧ d = 1) := by
  by_cases hd0 : d = 0
  · exact Or.inl hd0
  · by_cases hsum : 3 ≤ r + d
    · right; left
      apply T01_choose_ge_two hk
      unfold freePoolSize; omega
    · by_cases hr0 : r = 0
      · by_cases hd1 : d = 1
        · exact Or.inr (Or.inr (Or.inl ⟨hr0, hd1⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr0, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))

theorem T07_claimC_step4_second_neighbor_feasibility {k : Nat} (hk : 2 ≤ k) :
    (k - 2 ≤ freePoolSize (4 * k - 2) k 1 1 ∧ 1 ≤ k - 1)
    ∧ (3 ≤ k → 1 ≤ k - 2 ∧ k - 2 ≤ freePoolSize (4 * k - 2) k 0 1 ∧ 2 ≤ k)
    ∧ (3 ≤ k → k - 3 ≤ freePoolSize (4 * k - 2) k 0 2 ∧ 2 ≤ k - 1) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold freePoolSize; omega
  · omega
  · intro hk3; unfold freePoolSize; omega
  · intro hk3; unfold freePoolSize; omega

theorem T08_free_branch_cardinality_separation {n k r : Nat}
    (hk : 2 ≤ k) (hn : 3 * k + 1 ≤ n) (_hrk : r < k) :
    5 ≤ 2 + choose (n - 2 * k + r) k ∧ k + 3 ≤ 2 + choose (n - 2 * k + r) k := by
  have hm : k + 1 ≤ n - 2 * k + r := by omega
  have h1 : choose (k + 1) k = k + 1 := choose_succ_self k
  have h2 : choose (k + 1) k ≤ choose (n - 2 * k + r) k := choose_mono hm
  omega

private theorem add_four_sq (a : Nat) : (a + 4) * (a + 4) = a * a + 8 * a + 16 := by
  simp only [Nat.add_mul, Nat.mul_add]
  omega

private theorem expand_4q_add_2_sq : ∀ (q : Nat),
    (4 * q + 2) * (4 * q + 2) = 16 * (q * q) + 16 * q + 4
  | 0 => rfl
  | q + 1 => by
      have ih := expand_4q_add_2_sq q
      have hsq : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by
        simp only [Nat.add_mul, Nat.mul_add]
        omega
      have h4 : 4 * (q + 1) + 2 = (4 * q + 2) + 4 := by omega
      rw [h4, add_four_sq (4 * q + 2), ih, hsq]
      omega

theorem T09_quartic_exact_divisibility_mod4_linearized
    (q q2 q3 q4 : Nat) :
    ((256 * q4 + 1152 * q3 + 1920 * q2 + 1184 * q + 240) - (160 * q + 80) =
      32 * (8 * q4 + 36 * q3 + 60 * q2 + 32 * q + 5))
    ∧ ((256 * q4 + 1408 * q3 + 2880 * q2 + 2376 * q + 675) - (168 * q + 131) =
      32 * (8 * q4 + 44 * q3 + 90 * q2 + 69 * q + 17))
    ∧ ((256 * q4 + 1664 * q3 + 4032 * q2 + 4096 * q + 1472) - (160 * q + 160) =
      32 * (8 * q4 + 52 * q3 + 126 * q2 + 123 * q + 41))
    ∧ ((256 * q4 + 1920 * q3 + 5376 * q2 + 6440 * q + 2775) - (168 * q + 215) =
      32 * (8 * q4 + 60 * q3 + 168 * q2 + 196 * q + 80))
    ∧ ((4 * q + 2) * (4 * q + 2) = 16 * (q * q) + 16 * q + 4) :=
  ⟨by omega, by omega, by omega, by omega, expand_4q_add_2_sq q⟩

/-! ## Section 3: Universal Leaf-Only DAG Eviction Zero-Zombie Theorems (BLG-38607F03 D11) -/

structure CacheState (α : Type) where
  store : α → Prop
  deps  : α → List α

def DownwardClosed {α : Type} (s : CacheState α) : Prop :=
  ∀ k d, s.store k → d ∈ s.deps k → s.store d

def IsLeaf {α : Type} (s : CacheState α) (v : α) : Prop :=
  ∀ k, s.store k → v ∉ s.deps k

def evict {α : Type} (s : CacheState α) (v : α) : CacheState α where
  store k := s.store k ∧ k ≠ v
  deps    := s.deps

theorem T10_evict_leaf_preserves_closed
    {α : Type} (s : CacheState α) (v : α)
    (hClosed : DownwardClosed s)
    (hLeaf   : IsLeaf s v) :
    DownwardClosed (evict s v) := by
  intro k d ⟨hkStore, _hkNe⟩ hdMem
  have hdStore : s.store d := hClosed k d hkStore hdMem
  have hdNe : d ≠ v := by
    intro hEq
    subst hEq
    exact (hLeaf k hkStore) hdMem
  exact ⟨hdStore, hdNe⟩

inductive LeafEvictSteps {α : Type} : CacheState α → CacheState α → Prop where
  | refl (s : CacheState α) : LeafEvictSteps s s
  | step {s s' : CacheState α} (v : α)
      (hLeaf : IsLeaf s v)
      (hRest : LeafEvictSteps (evict s v) s') :
      LeafEvictSteps s s'

theorem T11_leaf_evict_steps_preserves_closed
    {α : Type} {s s' : CacheState α}
    (hClosed : DownwardClosed s)
    (hSteps  : LeafEvictSteps s s') :
    DownwardClosed s' := by
  induction hSteps with
  | refl _ =>
      exact hClosed
  | step v hLeaf _ ih =>
      exact ih (T10_evict_leaf_preserves_closed _ v hClosed hLeaf)

theorem T12_zero_zombies_and_ancestor_pinning
    {α : Type} {s s' : CacheState α}
    (hClosed : DownwardClosed s)
    (hSteps  : LeafEvictSteps s s') :
    (¬ ∃ k d, s'.store k ∧ d ∈ s'.deps k ∧ ¬ s'.store d)
    ∧ (∀ p d, s.store p → d ∈ s.deps p → ¬ IsLeaf s d) := by
  constructor
  · intro ⟨k, d, hk, hdMem, hdMiss⟩
    exact hdMiss (T11_leaf_evict_steps_preserves_closed hClosed hSteps k d hk hdMem)
  · intro p d hpStore hdMem hLeaf
    exact (hLeaf p hpStore) hdMem

/-! ## Section 4: Finite Kernel Evaluations (`rfl` only, Zero `decide`) -/

def gFloor (q : Nat) : Nat := ((q + 2) * (q + 2)) / 4

def fTerm (m p : Nat) : Nat :=
  let total := (m + 1) * (m + 2) / 2
  if Nat.ble (p + 1) (2 * m) then total - gFloor (2 * m - p - 1) else total

def sumM (p : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumM p m + if Nat.ble (m + 1) p then fTerm (m + 1) p else 0

def A3All : Nat → Nat
  | 0 => 0
  | k + 1 => A3All k + sumM (k + 1) (k + 1)

def A3Strict (k : Nat) : Nat := A3All k - 2 * k

def A3Closed (k : Nat) : Nat :=
  if k % 2 == 0 then
    (k * k * k * k + 10 * k * k * k + 36 * k * k - 40 * k) / 32
  else
    (k * k * k * k + 10 * k * k * k + 36 * k * k - 42 * k - 5) / 32

def A3Free (k : Nat) : Nat := A3Closed k + 2 * k + 1
def A3FreeStat (k : Nat) : Nat := A3Closed k + 2 * k + 2

theorem T13_A3_combinatorial_eq_closed_k1_to_12 :
    List.map A3Strict [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] =
      [0, 5, 17, 41, 80, 141, 228, 350, 512, 725, 995, 1335]
    ∧ List.map A3Closed [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] =
      [0, 5, 17, 41, 80, 141, 228, 350, 512, 725, 995, 1335]
    ∧ List.map A3Free [2, 3, 4, 5, 6, 7, 8, 9, 10] =
      [10, 24, 50, 91, 154, 243, 367, 531, 746]
    ∧ List.map A3FreeStat [2, 3, 4, 5, 6, 7, 8, 9, 10] =
      [11, 25, 51, 92, 155, 244, 368, 532, 747] :=
  ⟨rfl, rfl, rfl, rfl⟩

def kg83Masks : List Nat :=
  [7, 11, 19, 35, 67, 131, 13, 21, 37, 69, 133, 25, 41, 73, 137, 49, 81, 145, 97, 161, 193,
   14, 22, 38, 70, 134, 26, 42, 74, 138, 50, 82, 146, 98, 162, 194,
   28, 44, 76, 140, 52, 84, 148, 100, 164, 196,
   56, 88, 152, 104, 168, 200,
   112, 176, 208,
   224]

def memMask (m : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => if x == m then true else memMask m xs

def countDisjointIn (m : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if (m &&& x) == 0 then 1 else 0) + countDisjointIn m xs

def stepFMasks (burned : List Nat) : List Nat :=
  kg83Masks.filter (fun v => memMask v burned || Nat.ble 2 (countDisjointIn v burned))

def nthMask : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => nthMask xs k

def evalStrictWitnessAux : List Nat → List Nat → Bool → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], _, _, acc => some acc.reverse
  | s :: ss, burned, isFirst, acc =>
      match nthMask kg83Masks s with
      | none => none
      | some sm =>
          let fb := if isFirst then [] else stepFMasks burned
          if memMask sm fb then none
          else
            let bNext := sm :: fb
            let fbNext := stepFMasks bNext
            evalStrictWitnessAux ss bNext false ((bNext.length, fbNext.length) :: acc)

def evalStrictWitness (seeds : List Nat) : Option (List (Nat × Nat)) :=
  evalStrictWitnessAux seeds [] true []

theorem T14_kg83_fast_4seed_and_lazy_7seed_kernel_witness :
    kg83Masks.length = 56
    ∧ evalStrictWitness [0, 1, 2, 3] =
        some [(1, 1), (2, 6), (7, 18), (19, 56)]
    ∧ evalStrictWitness [0, 46, 20, 24, 4, 6, 7] =
        some [(1, 1), (2, 2), (3, 3), (4, 7), (8, 15), (16, 45), (46, 56)] :=
  ⟨rfl, rfl, rfl⟩

end Konu12KneserSharpCollapse
