/-!
Pure-Init Lean 4 analytical reduction for Written on the Wall II (Graffiti.pc)
Conjecture 184, sub-class Delta(G^2) <= n - 3 on n in {13, 14}.

Task: K4-WOWII184-DNM3-20261219
Package: FLEX-202612142208-ACFBC1
Author: Alp Albayrak (Istanbul, Turkiye)
Verification: Pure-Init Lean 4, constructive arithmetic via omega (no sorry, no decide).
-/

namespace Wowii184Dnm3Closure20261221

/-- Theorem 1 (k_out = 2, D_2 = 3, q = 1 elimination):
When Delta(G^2) = n - 3, D(G^2) = 3, and only q = 1 vertex z0 in Z_out lies in the
periphery B(G^2), every vertex u in B_1 = B(G^2) \ Z_out has k_3(u) = 1 and deg(u) >= 2.
Hence LHS(G) < n + 1 strictly for all n >= 4, p >= 1. -/
theorem kout2_d3_q1_eliminated
    (n p degZ0 sumDegB1 sumB : Nat)
    (hn : n >= 4)
    (hdz : degZ0 >= 2)
    (hdb : sumDegB1 >= 2 * p)
    (hsum : sumB + degZ0 + sumDegB1 = 2 * ((p + 1) * (n - 1)) + 2 * p) :
    (n - 3) * ((p + 1) * (n - 1)) + 2 * sumB < (n + 1) * ((p + 1) * (n - 1)) := by
  have hlin : (n - 3) * ((p + 1) * (n - 1)) + 4 * ((p + 1) * (n - 1)) =
      (n + 1) * ((p + 1) * (n - 1)) := by
    rw [<- Nat.add_mul]
    have h1 : n - 3 + 4 = n + 1 := by omega
    rw [h1]
  omega

/-- Theorem 2 (k_out = 2, D_2 = 3, q = 2 exact necessary surplus inequality):
When Delta(G^2) = n - 3, D(G^2) = 3, and q = 2 (both z0, z1 in B(G^2)), partitioning
B_1 into B_{1,1} (size p1, k_3 = 1) and B_{1,2} (size p2, k_3 = 2) with
surplus = sum_{u in B_{1,2}, deg(u) <= 3} (4 - deg(u)) >= 4 * p2 - sumDegB12,
LHS(G) > n + 1 strictly requires:
  (a) surplus + 2 * zz > degZ0 + degZ1, and
  (b) surplus >= 3 (since degZ0 >= 2, degZ1 >= 2, zz <= 1). -/
theorem kout2_d3_q2_surplus_necessary
    (n p1 p2 degZ0 degZ1 sumDegB11 sumDegB12 surplus zz sumB : Nat)
    (hn : n >= 6)
    (hdz0 : degZ0 >= 2)
    (hdz1 : degZ1 >= 2)
    (hdb1 : sumDegB11 >= 2 * p1)
    (hsurp : surplus + sumDegB12 >= 4 * p2)
    (hzz : zz <= 1)
    (hsum : sumB + degZ0 + degZ1 + sumDegB11 + sumDegB12 =
      2 * ((p1 + p2 + 2) * (n - 1)) + 2 * p1 + 4 * p2 + 2 * zz)
    (hviol : (n - 3) * ((p1 + p2 + 2) * (n - 1)) + 2 * sumB >
      (n + 1) * ((p1 + p2 + 2) * (n - 1))) :
    surplus + 2 * zz > degZ0 + degZ1 /\ surplus >= 3 := by
  have hlin : (n - 3) * ((p1 + p2 + 2) * (n - 1)) + 4 * ((p1 + p2 + 2) * (n - 1)) =
      (n + 1) * ((p1 + p2 + 2) * (n - 1)) := by
    rw [<- Nat.add_mul]
    have h1 : n - 3 + 4 = n + 1 := by omega
    rw [h1]
  omega

/-- Theorem 3 (Universal LHS < n + 2 ceiling for k_out = 2, D_2 = 3):
For all n >= 6, p >= 0, q >= 1, since sum_{B_1}(k_3 - deg) <= 0 and
sum_{B_2} k_3 <= 2 * p + 2 while sum_{B_2} deg >= 2 * q >= 2, we have
sumB <= 2 * (p + q) * (n - 1) + 2 * p, yielding LHS(G) < n + 2 universally. -/
theorem kout2_d3_lhs_lt_n_plus_2
    (n p q sumB : Nat)
    (hn : n >= 6)
    (hq : q >= 1)
    (hsum : sumB <= 2 * ((p + q) * (n - 1)) + 2 * p) :
    (n - 3) * ((p + q) * (n - 1)) + 2 * sumB < (n + 2) * ((p + q) * (n - 1)) := by
  have h1 : 4 * p < (p + q) * (n - 1) := by
    have hmul : (p + q) * 5 <= (p + q) * (n - 1) := Nat.mul_le_mul_left (p + q) (by omega)
    omega
  have hlin : (n - 3) * ((p + q) * (n - 1)) + 5 * ((p + q) * (n - 1)) =
      (n + 2) * ((p + q) * (n - 1)) := by
    rw [<- Nat.add_mul]
    have hb : n - 3 + 5 = n + 2 := by omega
    rw [hb]
  omega

/-- Theorem 4 (Universal LHS < n + 2 ceiling for D_2 = 4, Delta_2 = n - 4, Subcase B):
When B(G^2) = {0, 7} (|B| = 2) and sumB <= 6 * n - 16, for every n >= 10:
  LHS(G) <= (n - 4) + (6 * n - 16) / (n - 1) = n + 2 - 10 / (n - 1) < n + 2. -/
theorem d4_kout3_subcaseB_lhs_lt_n_plus_2
    (n sumB : Nat)
    (hn : n >= 10)
    (hsum : sumB <= 6 * n - 16) :
    (n - 4) * (2 * (n - 1)) + 2 * sumB < (n + 2) * (2 * (n - 1)) := by
  have h1 : (n - 4) * (2 * (n - 1)) + 6 * (2 * (n - 1)) = (n + 2) * (2 * (n - 1)) := by
    rw [<- Nat.add_mul]
    have h2 : n - 4 + 6 = n + 2 := by omega
    rw [h2]
  omega

/-- Theorem 5 (Exact deficit bound for D_2 = 4, Delta_2 = n - 4, Subcase B):
With B(G^2) = {0, 7} and sumB = 32 + 6 * (n - 8) - totalDeficit,
LHS(G) > n + 1 strictly requires totalDeficit <= 32 + 6 * (n - 8) - 5 * (n - 1) - 1. -/
theorem d4_kout3_subcaseB_deficit_bound
    (n sumB totalDeficit : Nat)
    (hn : n >= 10)
    (hsum : sumB + totalDeficit = 32 + 6 * (n - 8))
    (hviol : (n - 4) * (2 * (n - 1)) + 2 * sumB > (n + 1) * (2 * (n - 1))) :
    totalDeficit <= 32 + 6 * (n - 8) - 5 * (n - 1) - 1 := by
  have h1 : (n - 4) * (2 * (n - 1)) + 5 * (2 * (n - 1)) = (n + 1) * (2 * (n - 1)) := by
    rw [<- Nat.add_mul]
    have h2 : n - 4 + 5 = n + 1 := by omega
    rw [h2]
  omega

/-- Theorem 6 (Analytical elimination of cell (n = 14, D_2 = 3, Delta_2 = 10), k_out = 3):
Since k_3(u) <= 3 and deg(u) >= 2 for u in B_1, and q <= 3 gives q*(q-1) - 2*q <= 0,
we have sumB <= 26 * (p + q) + 4 * p, which implies LHS(G) < 15 = n + 1 for all p >= 0, q >= 1. -/
theorem kout3_d3_n14_eliminated
    (p q sumB : Nat)
    (hq : q >= 1)
    (hsum : sumB <= 26 * (p + q) + 4 * p) :
    10 * (p + q) * 13 + 2 * sumB < 15 * (p + q) * 13 := by
  omega

/-- Theorem 7 (Analytical elimination of cell (n = 14, D_2 = 4, Delta_2 = 9), k_out = 4):
Each u in B_1 satisfies rowSum(u) <= 30 (since n_3(u) >= 2 forces k_4(u) <= 2),
and each z in B_2 satisfies rowSum(z) <= 32 + p + q with 1 <= q <= 4.
Hence LHS(G) < 15 = n + 1 strictly for all valid (p, q). -/
theorem d4_kout4_n14_tight_eliminated
    (p q sumB : Nat)
    (hq1 : q >= 1)
    (hq4 : q <= 4)
    (hsum : sumB <= 30 * p + q * (32 + p + q)) :
    9 * (p + q) * 13 + 2 * sumB < 15 * (p + q) * 13 := by
  have hqp : q * p <= 4 * p := Nat.mul_le_mul_right p hq4
  have hqq : q * q <= 4 * q := Nat.mul_le_mul_right q hq4
  have hexp : q * (32 + p + q) = 32 * q + q * p + q * q := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm q 32]
  omega

/-- Theorem 8 (Universal gamma_c <= 4 elimination under LHS < n + 2):
Whenever rad(G) >= 3 implies b(G) >= 6 and LHS(G) < n + 2, any graph with gamma_c(G) <= 4
satisfies RHS(G) = n - gamma_c(G) + b(G) >= n + 2 > LHS(G). -/
theorem gamma_c_le_4_eliminated
    (n gamma_c b lhsNum den : Nat)
    (hgc : gamma_c <= 4)
    (hgn : gamma_c <= n)
    (hb : b >= 6)
    (hlhs : lhsNum < (n + 2) * den) :
    lhsNum < (n - gamma_c + b) * den := by
  have hle : (n + 2) * den <= (n - gamma_c + b) * den :=
    Nat.mul_le_mul_right den (by omega)
  omega

end Wowii184Dnm3Closure20261221
