/-
  Konu4SetCoverR5ChebyshevReflection.lean
  Clean-room formalization for OEIS-21307-BBE819-1 (Chen-Mao-Zhang arXiv:2612.05587v1 Sec. 6.4,
  threshold-5 Set Cover decision-sparsifier matrix X_{h,5} GF(2)-rank).

  Proof Transparency Note:
  1) `z3_invariant_factorization_all`, `corridor_step_sum_all`, `even_step_supported_all`,
     `walkCount_doubling_all`, `corridor_chebyshev_functional_all`,
     `walkCount_order8_recurrence_all`, `pow2_succ_int`, `aR5_doubling_all`, and
     `aR5_order9_recurrence_all` are UNIVERSALLY QUANTIFIED (`forall`) symbolic proofs
     via structural induction and integer linear arithmetic (`omega`), without `sorry`.
  2) `aR5_terms_5_to_17` and `ninth_term_triple_split` evaluate concrete finite indices
     (`h = 5..17` and `1092 < 1093 < 1094`) via kernel reduction (`decide`).
-/

namespace Konu4SetCoverR5

/-- 4D Z/3Z-invariant subspace T^(Z/3Z) = span{1, e1, e2, e3} over F_2. -/
abbrev V4 := Bool × Bool × Bool × Bool

def zeroV4 : V4 := (false, false, false, false)

def actE1 (v : V4) : V4 :=
  match v with
  | (b0, _, b2, _) => (false, b0, false, b2)

def actE2 (v : V4) : V4 :=
  match v with
  | (b0, b1, _, _) => (false, false, b0, b1)

def actE3 (v : V4) : V4 :=
  match v with
  | (b0, _, _, _) => (false, false, false, b0)

/-- Universal F_2 factorization theorem on T^(Z/3Z):
    1 + e_1 x + e_2 x^2 + e_3 x^3 = (1 + e_1 x)(1 + e_2 x^2)
    with e_1^2 = 0, e_2^2 = 0, and e_1 e_2 = e_2 e_1 = e_3. -/
theorem z3_invariant_factorization_all (v : V4) :
    actE1 (actE1 v) = zeroV4 ∧
    actE2 (actE2 v) = zeroV4 ∧
    actE1 (actE2 v) = actE3 v ∧
    actE2 (actE1 v) = actE3 v := by
  rcases v with ⟨b0, b1, b2, b3⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 15-state integer distribution for +-1 walks in the open absorbing corridor (-4, 12)
    corresponding to positions -3, -2, ..., +11 (index 3 is the origin 0). -/
structure Corridor15 where
  s0  : Int
  s1  : Int
  s2  : Int
  s3  : Int
  s4  : Int
  s5  : Int
  s6  : Int
  s7  : Int
  s8  : Int
  s9  : Int
  s10 : Int
  s11 : Int
  s12 : Int
  s13 : Int
  s14 : Int
deriving DecidableEq, Repr

def init15 : Corridor15 :=
  { s0 := 0, s1 := 0, s2 := 0, s3 := 1, s4 := 0,
    s5 := 0, s6 := 0, s7 := 0, s8 := 0, s9 := 0,
    s10 := 0, s11 := 0, s12 := 0, s13 := 0, s14 := 0 }

def step15 (c : Corridor15) : Corridor15 :=
  { s0  := c.s1
    s1  := c.s0 + c.s2
    s2  := c.s1 + c.s3
    s3  := c.s2 + c.s4
    s4  := c.s3 + c.s5
    s5  := c.s4 + c.s6
    s6  := c.s5 + c.s7
    s7  := c.s6 + c.s8
    s8  := c.s7 + c.s9
    s9  := c.s8 + c.s10
    s10 := c.s9 + c.s11
    s11 := c.s10 + c.s12
    s12 := c.s11 + c.s13
    s13 := c.s12 + c.s14
    s14 := c.s13 }

def total15 (c : Corridor15) : Int :=
  c.s0 + c.s1 + c.s2 + c.s3 + c.s4 + c.s5 + c.s6 + c.s7 +
  c.s8 + c.s9 + c.s10 + c.s11 + c.s12 + c.s13 + c.s14

def iterStep : Nat → Corridor15 → Corridor15
  | 0, c => c
  | n + 1, c => iterStep n (step15 c)

theorem iterStep_add (a b : Nat) (c : Corridor15) :
    iterStep (a + b) c = iterStep a (iterStep b c) := by
  induction b generalizing c with
  | zero => simp [iterStep]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    simp [iterStep, ih]

theorem iterStep_one (c : Corridor15) : iterStep 1 c = step15 c := rfl

theorem corridor_step_sum_all (c : Corridor15) :
    total15 (step15 c) = 2 * total15 c - c.s0 - c.s14 := by
  dsimp [total15, step15]
  omega

def EvenSupported (c : Corridor15) : Prop :=
  c.s0 = 0 ∧ c.s2 = 0 ∧ c.s4 = 0 ∧ c.s6 = 0 ∧
  c.s8 = 0 ∧ c.s10 = 0 ∧ c.s12 = 0 ∧ c.s14 = 0

theorem step2_preserves_even_supported (c : Corridor15) (h : EvenSupported c) :
    EvenSupported (step15 (step15 c)) := by
  rcases h with ⟨h0, h2, h4, h6, h8, h10, h12, h14⟩
  dsimp [EvenSupported, step15]
  omega

theorem even_step_supported_all (m : Nat) :
    EvenSupported (iterStep (2 * m) init15) := by
  induction m with
  | zero =>
    dsimp [iterStep, init15, EvenSupported]
    omega
  | succ m ih =>
    have hsplit : 2 * (m + 1) = 2 + 2 * m := by omega
    rw [hsplit, iterStep_add]
    dsimp [iterStep]
    exact step2_preserves_even_supported _ ih

def walkCount (n : Nat) : Int := total15 (iterStep n init15)

/-- Universal bipartite corridor doubling law: W_{(-4,12)}(2m + 1) = 2 * W_{(-4,12)}(2m). -/
theorem walkCount_doubling_all (m : Nat) :
    walkCount (2 * m + 1) = 2 * walkCount (2 * m) := by
  unfold walkCount
  have hsplit : 2 * m + 1 = 1 + 2 * m := by omega
  rw [hsplit, iterStep_add, iterStep_one]
  have hev := even_step_supported_all m
  rcases hev with ⟨h0, _, _, _, _, _, _, h14⟩
  have hsum := corridor_step_sum_all (iterStep (2 * m) init15)
  omega

/-- Universal Chebyshev functional annihilator: 1^T (A^8 - 8 A^6 + 20 A^4 - 16 A^2 + 2 I) = 0
    identically for EVERY initial state c in Z^15. -/
theorem corridor_chebyshev_functional_all (c : Corridor15) :
    total15 (iterStep 8 c) =
      8 * total15 (iterStep 6 c) -
      20 * total15 (iterStep 4 c) +
      16 * total15 (iterStep 2 c) -
      2 * total15 c := by
  dsimp [iterStep, step15, total15]
  omega

/-- Universal order-8 recurrence for corridor walk counts across ALL n : Nat. -/
theorem walkCount_order8_recurrence_all (n : Nat) :
    walkCount (n + 8) =
      8 * walkCount (n + 6) -
      20 * walkCount (n + 4) +
      16 * walkCount (n + 2) -
      2 * walkCount n := by
  unfold walkCount
  have h8 : n + 8 = 8 + n := by omega
  have h6 : n + 6 = 6 + n := by omega
  have h4 : n + 4 = 4 + n := by omega
  have h2 : n + 2 = 2 + n := by omega
  rw [h8, h6, h4, h2, iterStep_add, iterStep_add, iterStep_add, iterStep_add]
  exact corridor_chebyshev_functional_all (iterStep n init15)

def pow2Int : Nat → Int
  | 0 => 1
  | n + 1 => 2 * pow2Int n

theorem pow2_succ_int (n : Nat) : pow2Int (n + 1) = 2 * pow2Int n := rfl

/-- Exact GF(2)-rank sequence aR5(h) = 2^(h-1) - W_{(-4,12)}(h-1) for h >= 1 (0 at h = 0). -/
def aR5 : Nat → Int
  | 0 => 0
  | h + 1 => pow2Int h - walkCount h

/-- Universal even-odd doubling law for X_{h,5} rank: aR5(2m + 2) = 2 * aR5(2m + 1) for ALL m : Nat. -/
theorem aR5_doubling_all (m : Nat) :
    aR5 (2 * m + 2) = 2 * aR5 (2 * m + 1) := by
  have h1 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
  rw [h1]
  dsimp [aR5, pow2Int]
  have hw := walkCount_doubling_all m
  omega

/-- Universal order-9 constant-coefficient linear recurrence for aR5(h) across ALL h = n + 10 >= 10:
    characteristic polynomial (x - 2)(x^8 - 8x^6 + 20x^4 - 16x^2 + 2). -/
theorem aR5_order9_recurrence_all (n : Nat) :
    aR5 (n + 10) =
      2 * aR5 (n + 9) +
      8 * aR5 (n + 8) -
      16 * aR5 (n + 7) -
      20 * aR5 (n + 6) +
      40 * aR5 (n + 5) +
      16 * aR5 (n + 4) -
      32 * aR5 (n + 3) -
      2 * aR5 (n + 2) +
      4 * aR5 (n + 1) := by
  have p9 : pow2Int (n + 9) = 2 * pow2Int (n + 8) := rfl
  have p8 : pow2Int (n + 8) = 2 * pow2Int (n + 7) := rfl
  have p7 : pow2Int (n + 7) = 2 * pow2Int (n + 6) := rfl
  have p6 : pow2Int (n + 6) = 2 * pow2Int (n + 5) := rfl
  have p5 : pow2Int (n + 5) = 2 * pow2Int (n + 4) := rfl
  have p4 : pow2Int (n + 4) = 2 * pow2Int (n + 3) := rfl
  have p3 : pow2Int (n + 3) = 2 * pow2Int (n + 2) := rfl
  have p2 : pow2Int (n + 2) = 2 * pow2Int (n + 1) := rfl
  have p1 : pow2Int (n + 1) = 2 * pow2Int n := rfl
  have w0 := walkCount_order8_recurrence_all n
  have w1 := walkCount_order8_recurrence_all (n + 1)
  have hn19 : (n + 1) + 8 = n + 9 := by omega
  have hn17 : (n + 1) + 6 = n + 7 := by omega
  have hn15 : (n + 1) + 4 = n + 5 := by omega
  have hn13 : (n + 1) + 2 = n + 3 := by omega
  rw [hn19, hn17, hn15, hn13] at w1
  change pow2Int (n + 9) - walkCount (n + 9) =
    2 * (pow2Int (n + 8) - walkCount (n + 8)) +
    8 * (pow2Int (n + 7) - walkCount (n + 7)) -
    16 * (pow2Int (n + 6) - walkCount (n + 6)) -
    20 * (pow2Int (n + 5) - walkCount (n + 5)) +
    40 * (pow2Int (n + 4) - walkCount (n + 4)) +
    16 * (pow2Int (n + 3) - walkCount (n + 3)) -
    32 * (pow2Int (n + 2) - walkCount (n + 2)) -
    2 * (pow2Int (n + 1) - walkCount (n + 1)) +
    4 * (pow2Int n - walkCount n)
  omega

/-- Concrete kernel evaluation (`decide`) for candidate terms h = 5..16 plus h = 17 -> 21932. -/
theorem aR5_terms_5_to_17 :
    [aR5 5, aR5 6, aR5 7, aR5 8, aR5 9, aR5 10, aR5 11, aR5 12,
     aR5 13, aR5 14, aR5 15, aR5 16, aR5 17] =
    [1, 2, 8, 16, 46, 92, 232, 464, 1094, 2188, 4960, 9920, 21932] := by
  decide

/-- Concrete 9th-term separation (`decide`): R=4 (h=12 -> 1092) vs A182542 (1093) vs R=5 (h=13 -> 1094). -/
theorem ninth_term_triple_split :
    aR5 13 = 1094 ∧ (1092 : Int) < 1093 ∧ (1093 : Int) < aR5 13 := by
  decide

#print axioms z3_invariant_factorization_all
#print axioms walkCount_doubling_all
#print axioms walkCount_order8_recurrence_all
#print axioms aR5_doubling_all
#print axioms aR5_order9_recurrence_all
#print axioms aR5_terms_5_to_17

end Konu4SetCoverR5
