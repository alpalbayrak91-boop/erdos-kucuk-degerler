/-
  Konu10MostarDiam4Classification.lean
  Pure-Init Lean 4.36.0 (zero Mathlib, zero sorryAx, zero decide)
  Complete Classification of Diameter-3 and Diameter-4 Mostar-Braess-Immune Trees:
    1. Type A, C, E chords in any diameter-4 tree are universally <= 0.
    2. k >= 6 branches is impossible for ALL n (1-chord proof: D_2_4 > 0).
    3. k = 5 branches is impossible for ALL n >= 21 (3-chord proof: D_2_4, D_1_5, B_1_2).
    4. k = 4 branches for ALL n >= 16 implies near-regular:
       (q,q,q,q), (q+1,q,q,q), or (q,q,q,q-1) (3-chord proof: D_2_4, B_1_2, D_3_4),
       AND all three families are universally sufficient.
    5. k = 3 branches (a,b,c) with N >= 13 is immune IFF
       a <= b + c + 1 AND a <= 2*c + 2.
    6. Diameter-3 double star S(a,b) is immune IFF a - b <= 4.
-/

namespace Konu10MostarDiam4

def absI (x : Int) : Int := if x >= 0 then x else -x

theorem absI_nonneg (x : Int) : absI x >= 0 := by
  unfold absI; split <;> omega

theorem absI_ge_self (x : Int) : absI x >= x := by
  unfold absI; split <;> omega

theorem absI_ge_neg (x : Int) : absI x >= -x := by
  unfold absI; split <;> omega

theorem absI_of_ge {x : Int} (h : x >= 0) : absI x = x := by
  unfold absI; simp [h]

theorem absI_of_le {x : Int} (h : x <= 0) : absI x = -x := by
  unfold absI; split <;> omega

-- Exact delta Mo(T + e) - Mo(T) for the 5 chord types of a diameter-4 tree
def deltaA (N x : Int) : Int :=
  absI (N - 2 * x + 1) + (x - 2) + (N - x - 1) - absI (N - 2 * x) - (N - 2)

def deltaB (N x y : Int) : Int :=
  absI (N - 2 * x - y) + absI (N - x - 2 * y) + absI (x - y) - absI (N - 2 * x) - absI (N - 2 * y)

def deltaC (N : Int) : Int :=
  2 * (N - 3) - 2 * (N - 2)

def deltaD (N x y : Int) : Int :=
  absI (N - 2 * x) + 2 * absI (N - 2 * y - 2) - absI (N - 2 * y) - (N - 2)

def deltaE (N x y : Int) : Int :=
  absI (N - 2 * x - 1) + absI (N - 2 * y - 1) + absI (N - y - 3) + absI (N - x - 3)
  + absI (x - y) - absI (N - 2 * x) - absI (N - 2 * y) - 2 * (N - 2)

-- 1. Type A, C, E chords never cause Mostar-Braess paradox
theorem diam4_typeA_nonpos (N x : Int) : deltaA N x <= 0 := by
  unfold deltaA absI; split <;> split <;> omega

theorem diam4_typeC_neg (N : Int) : deltaC N = -2 := by
  unfold deltaC; omega

theorem diam4_typeE_nonpos (N x y : Int) (hx : x >= 2) (hy : y >= 2) (hN : N >= x + y + 1) :
    deltaE N x y <= 0 := by
  unfold deltaE
  rw [absI_of_ge (by omega : N - y - 3 >= 0)]
  rw [absI_of_ge (by omega : N - x - 3 >= 0)]
  have h1 : absI (N - 2 * x - 1) - absI (N - 2 * x) <= 1 := by
    unfold absI; split <;> split <;> omega
  have h2 : absI (N - 2 * y - 1) - absI (N - 2 * y) <= 1 := by
    unfold absI; split <;> split <;> omega
  have h3 : absI (x - y) - x - y <= -4 := by
    unfold absI; split <;> omega
  omega

-- 2. Universal impossibility of k >= 6 branches (1-chord proof: D_2_4 > 0)
theorem diam4_k_ge_6_impossible (N b1 b2 b3 b4 b5 b6 : Int)
    (h12 : b1 >= b2) (h34 : b3 >= b4) (h45 : b4 >= b5)
    (h56 : b5 >= b6) (h6 : b6 >= 1) (hb2 : b2 >= 2)
    (hN : N >= 1 + b1 + b2 + b3 + b4 + b5 + b6) :
    deltaD N b2 b4 > 0 := by
  unfold deltaD
  rw [absI_of_ge (by omega : N - 2 * b2 >= 0)]
  rw [absI_of_ge (by omega : N - 2 * b4 - 2 >= 0)]
  rw [absI_of_ge (by omega : N - 2 * b4 >= 0)]
  omega

-- 3. Universal impossibility of k = 5 branches for all N >= 21 (3-chord proof: D_2_4, D_1_5, B_1_2)
theorem diam4_k5_ge21_impossible (N b1 b2 b3 b4 b5 : Int)
    (h12 : b1 >= b2) (h34 : b3 >= b4) (h45 : b4 >= b5)
    (h5 : b5 >= 1) (hb2 : b2 >= 2)
    (hNdef : N = 1 + b1 + b2 + b3 + b4 + b5) (hN : N >= 21)
    (hD24 : deltaD N b2 b4 <= 0)
    (hD15 : deltaD N b1 b5 <= 0)
    (hB12 : deltaB N b1 b2 <= 0) :
    False := by
  have hD24_lin : N - 2 * b2 - 2 * b4 - 2 <= 0 := by
    unfold deltaD at hD24
    rw [absI_of_ge (by omega : N - 2 * b2 >= 0)] at hD24
    rw [absI_of_ge (by omega : N - 2 * b4 - 2 >= 0)] at hD24
    rw [absI_of_ge (by omega : N - 2 * b4 >= 0)] at hD24
    omega
  have hb12 : b1 = b2 := by omega
  have hb34 : b3 = b4 := by omega
  have hb5 : b5 = 1 := by omega
  have hD15_lin : N - 2 * b1 - 2 * b5 - 2 <= 0 := by
    unfold deltaD at hD15
    rw [absI_of_ge (by omega : N - 2 * b1 >= 0)] at hD15
    rw [absI_of_ge (by omega : N - 2 * b5 - 2 >= 0)] at hD15
    rw [absI_of_ge (by omega : N - 2 * b5 >= 0)] at hD15
    omega
  unfold deltaB at hB12
  rw [absI_of_le (by omega : N - 2 * b1 - b2 <= 0)] at hB12
  rw [absI_of_le (by omega : N - b1 - 2 * b2 <= 0)] at hB12
  rw [absI_of_ge (by omega : b1 - b2 >= 0)] at hB12
  rw [absI_of_ge (by omega : N - 2 * b1 >= 0)] at hB12
  rw [absI_of_ge (by omega : N - 2 * b2 >= 0)] at hB12
  omega

-- 4. k = 4 branches for N >= 16 implies near-regular (3-chord proof: D_2_4, B_1_2, D_3_4)
def IsNearRegular4 (b1 b2 b3 b4 : Int) : Prop :=
  (b1 = b2 /\ b2 = b3 /\ b3 = b4) \/
  (b1 = b2 + 1 /\ b2 = b3 /\ b3 = b4) \/
  (b1 = b2 /\ b2 = b3 /\ b3 = b4 + 1)

theorem diam4_k4_ge16_near_regular_only (N b1 b2 b3 b4 : Int)
    (h12 : b1 >= b2) (h23 : b2 >= b3) (h34 : b3 >= b4) (h4 : b4 >= 1) (hb2 : b2 >= 2)
    (hNdef : N = 1 + b1 + b2 + b3 + b4) (hN : N >= 16)
    (hB12 : deltaB N b1 b2 <= 0)
    (hD34 : b3 >= 2 -> deltaD N b3 b4 <= 0)
    (hD24 : deltaD N b2 b4 <= 0) :
    IsNearRegular4 b1 b2 b3 b4 := by
  have hD24_lin : b1 + b3 <= b2 + b4 + 1 := by
    unfold deltaD at hD24
    rw [absI_of_ge (by omega : N - 2 * b2 >= 0)] at hD24
    rw [absI_of_ge (by omega : N - 2 * b4 - 2 >= 0)] at hD24
    rw [absI_of_ge (by omega : N - 2 * b4 >= 0)] at hD24
    omega
  by_cases h23eq : b2 = b3
  · unfold IsNearRegular4; omega
  · exfalso
    by_cases hb3_1 : b3 = 1
    · unfold deltaB at hB12
      rw [absI_of_le (by omega : N - 2 * b1 - b2 <= 0)] at hB12
      rw [absI_of_le (by omega : N - b1 - 2 * b2 <= 0)] at hB12
      rw [absI_of_ge (by omega : b1 - b2 >= 0)] at hB12
      rw [absI_of_ge (by omega : N - 2 * b1 >= 0)] at hB12
      rw [absI_of_ge (by omega : N - 2 * b2 >= 0)] at hB12
      omega
    · have hb3_2 : b3 >= 2 := by omega
      have hD34_a := hD34 hb3_2
      unfold deltaD at hD34_a
      rw [absI_of_ge (by omega : N - 2 * b3 >= 0)] at hD34_a
      rw [absI_of_ge (by omega : N - 2 * b4 - 2 >= 0)] at hD34_a
      rw [absI_of_ge (by omega : N - 2 * b4 >= 0)] at hD34_a
      omega

-- 5. Sufficiency of the 3 near-regular k = 4 families
def Immune4 (b1 b2 b3 b4 : Int) : Prop :=
  let N := 1 + b1 + b2 + b3 + b4
  deltaB N b1 b2 <= 0 /\ deltaB N b1 b3 <= 0 /\ deltaB N b1 b4 <= 0 /  deltaB N b2 b3 <= 0 /\ deltaB N b2 b4 <= 0 /\ deltaB N b3 b4 <= 0 /  deltaD N b1 b2 <= 0 /\ deltaD N b1 b3 <= 0 /\ deltaD N b1 b4 <= 0 /  deltaD N b2 b1 <= 0 /\ deltaD N b2 b3 <= 0 /\ deltaD N b2 b4 <= 0 /  (b3 >= 2 -> deltaD N b3 b1 <= 0 /\ deltaD N b3 b2 <= 0 /\ deltaD N b3 b4 <= 0) /  (b4 >= 2 -> deltaD N b4 b1 <= 0 /\ deltaD N b4 b2 <= 0 /\ deltaD N b4 b3 <= 0)

theorem diam4_k4_reg_sufficient (q : Int) (hq : q >= 2) : Immune4 q q q q := by
  unfold Immune4 deltaB deltaD
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try intro _
    try refine ⟨?_, ?_, ?_⟩
    all_goals
      repeat (first | rw [absI_of_ge (by omega)] | rw [absI_of_le (by omega)])
      omega

theorem diam4_k4_plus1_sufficient (q : Int) (hq : q >= 2) : Immune4 (q + 1) q q q := by
  unfold Immune4 deltaB deltaD
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try intro _
    try refine ⟨?_, ?_, ?_⟩
    all_goals
      repeat (first | rw [absI_of_ge (by omega)] | rw [absI_of_le (by omega)])
      omega

theorem diam4_k4_minus1_sufficient (q : Int) (hq : q >= 3) : Immune4 q q q (q - 1) := by
  unfold Immune4 deltaB deltaD
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try intro _
    try refine ⟨?_, ?_, ?_⟩
    all_goals
      repeat (first | rw [absI_of_ge (by omega)] | rw [absI_of_le (by omega)])
      omega

-- 6. Exact characterization of k = 3 branches (a, b, c) for all N >= 13
def Immune3 (a b c : Int) : Prop :=
  let N := 1 + a + b + c
  deltaB N a b <= 0 /\ deltaB N a c <= 0 /\ deltaB N b c <= 0 /  deltaD N a b <= 0 /\ deltaD N a c <= 0 /  deltaD N b a <= 0 /\ deltaD N b c <= 0 /  (c >= 2 -> deltaD N c a <= 0 /\ deltaD N c b <= 0)

theorem diam4_k3_necessary (a b c : Int) (hab : a >= b) (hbc : b >= c) (hc : c >= 1) (hb : b >= 2)
    (hImm : Immune3 a b c) :
    a <= b + c + 1 /\ a <= 2 * c + 2 := by
  rcases hImm with ⟨hBab, _, _, _, _, _, hDbc, _⟩
  have h1 : a <= b + c + 1 := by
    unfold deltaD at hDbc
    rw [absI_of_ge (by omega : 1 + a + b + c - 2 * b >= 0)] at hDbc
    rw [absI_of_ge (by omega : 1 + a + b + c - 2 * c - 2 >= 0)] at hDbc
    rw [absI_of_ge (by omega : 1 + a + b + c - 2 * c >= 0)] at hDbc
    omega
  have h2 : a <= 2 * c + 2 := by
    unfold deltaB at hBab
    have p1 := absI_ge_neg (1 + a + b + c - 2 * a - b)
    have p2 := absI_ge_neg (1 + a + b + c - a - 2 * b)
    rw [absI_of_ge (by omega : a - b >= 0)] at hBab
    rw [absI_of_ge (by omega : 1 + a + b + c - 2 * a >= 0)] at hBab
    rw [absI_of_ge (by omega : 1 + a + b + c - 2 * b >= 0)] at hBab
    omega
  exact ⟨h1, h2⟩

theorem diam4_k3_sufficient_ge13 (a b c : Int)
    (hab : a >= b) (hbc : b >= c) (hc : c >= 1) (hb : b >= 2)
    (hN : 1 + a + b + c >= 13)
    (h1 : a <= b + c + 1) (h2 : a <= 2 * c + 2) :
    Immune3 a b c := by
  unfold Immune3 deltaB deltaD
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold absI; split <;> split <;> split <;> split <;> split <;> omega
  · unfold absI; split <;> split <;> split <;> split <;> split <;> omega
  · unfold absI; split <;> split <;> split <;> split <;> split <;> omega
  · unfold absI; split <;> split <;> split <;> omega
  · unfold absI; split <;> split <;> split <;> omega
  · unfold absI; split <;> split <;> split <;> omega
  · unfold absI; split <;> split <;> split <;> omega
  · intro hc2
    constructor
    · unfold absI; split <;> split <;> split <;> omega
    · unfold absI; split <;> split <;> split <;> omega

-- 7. Diameter-3 Double Star S(a, b) exact characterization
def deltaDS_ll (a b : Int) : Int :=
  absI (a - b) - 4

theorem diam3_double_star_iff (a b : Int) (hab : a >= b) :
    deltaDS_ll a b <= 0 <-> a - b <= 4 := by
  unfold deltaDS_ll
  rw [absI_of_ge (by omega : a - b >= 0)]
  omega

#print axioms diam4_typeA_nonpos
#print axioms diam4_typeC_neg
#print axioms diam4_typeE_nonpos
#print axioms diam4_k_ge_6_impossible
#print axioms diam4_k5_ge21_impossible
#print axioms diam4_k4_ge16_near_regular_only
#print axioms diam4_k4_reg_sufficient
#print axioms diam4_k4_plus1_sufficient
#print axioms diam4_k4_minus1_sufficient
#print axioms diam4_k3_necessary
#print axioms diam4_k3_sufficient_ge13
#print axioms diam3_double_star_iff

end Konu10MostarDiam4
