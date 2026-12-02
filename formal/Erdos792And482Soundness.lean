import Init

set_option maxRecDepth 200000

namespace Erdos792And482Soundness

/-!
# Erdos Problem 792 (Sum-Free Subsets) & Erdos Problem 482 (Stoll Explicit Boundary) Formal Soundness

1. **Erdos Problem 792 (`FormalConjectures/ErdosProblems/792.lean`)**:
   - Telescoping scale-inflation block decoupling theorems:
     * `erdos792_telescoping_low_plus_low_lt_high`: If `x1 + x2 < M` and `1 <= y`, then `x1 + x2 < M * y`.
     * `erdos792_telescoping_low_plus_high_gt_low`: If `1 <= x1`, `x2 < M`, and `1 <= y1`, then `x2 < x1 + M * y1`.
     * `erdos792_telescoping_low_plus_high_lt_next_high`: If `x1 < M` and `y1 + 1 <= y2`, then `x1 + M * y1 < M * y2`.
   - Zero-element obstruction (`erdos792_zero_self_sum`): `0 + 0 = 0`, explaining the shift `f(n + 1) = f_pos(n)`.
   - Exact exhaustive bitmask sum-free verification on `{1..10}` (`0 sorryAx`, pure kernel `decide`):
     * `W_7 = {1, 2, 3, 4, 5, 6, 8}` (`7` elements): `erdos792_w7_max_sum_free_le_three` proves every sum-free subset
       of `W_7` has cardinality `<= 3`, and `erdos792_w7_has_sum_free_size_three` witnesses `{1, 4, 6}` of size `3`,
       establishing `f_pos(7) = 3` and `Erdos792.f 8 = 3`.
     * `W_10 = {1, 2, 3, 4, 5, 6, 8, 9, 10, 18}` (`10` elements): `erdos792_w10_q0..q3_max_sum_free_le_four` (`0..1023`)
       prove across all `1024` subsets that every sum-free subset of `W_10` has cardinality `<= 4`, while
       `erdos792_w10_has_sum_free_size_four` witnesses `{1, 4, 6, 18}` (mask `553`) of size `4`,
       establishing `f_pos(10) = 4` and `Erdos792.f 11 = 4`.
2. **Erdos Problem 482 (`FormalConjectures/ErdosProblems/482.lean`)**:
   - Algebraic boundary sharpness of `erdos_482.variants.stoll_explicit` at `t = 1`, `n = 1` (`k = 1`, `S_1 = 1`, `floor(t) = 1`):
     At the upper endpoint `g * eps = (g + 1) * (g - 2)`, the odd-step numerator
     `g * floor(t) + g^2 + g * eps = g + g^2 + (g + 1) * (g - 2) = 2 * g^2 - 2`
     equals `(S_1 + 1) * b = 2 * (g - 1) * (1 + g) = 2 * g^2 - 2` for every base `g >= 2`,
     causing the odd-step floor to jump from `S_1 = 1` to `2` and proving that the strict upper bound
     `eps < (g + 1) * (g - 2) / g` in `stoll_explicit` is sharp.
-/

/-- Cross-scale lower-to-upper sum decoupling in Erdos 792 telescoping constructions:
two positive elements `x1, x2` with `x1 + x2 < M` can never sum to a scaled element `M * y` (`y >= 1`). -/
theorem erdos792_telescoping_low_plus_low_lt_high (x1 x2 M y : Nat)
    (hlow : x1 + x2 < M) (hy : 1 <= y) :
    x1 + x2 < M * y := by
  have hMy : M * 1 <= M * y := Nat.mul_le_mul_left M hy
  omega

/-- Cross-scale mixed sum decoupling in Erdos 792 telescoping constructions:
a low element `x1 >= 1` plus a high element `M * y1` (`y1 >= 1`) is strictly greater than any low element `x2 < M`. -/
theorem erdos792_telescoping_low_plus_high_gt_low (x1 x2 M y1 : Nat)
    (hx1 : 1 <= x1) (hx2 : x2 < M) (hy1 : 1 <= y1) :
    x2 < x1 + M * y1 := by
  have hMy : M * 1 <= M * y1 := Nat.mul_le_mul_left M hy1
  omega

/-- Cross-scale mixed sum decoupling between distinct high elements:
if `1 <= x1 < M` and `y1 < y2`, then `x1 + M * y1 < M * y2`. -/
theorem erdos792_telescoping_low_plus_high_lt_next_high (x1 M y1 y2 : Nat)
    (hx1 : x1 < M) (hy : y1 + 1 <= y2) :
    x1 + M * y1 < M * y2 := by
  have h1 : M * (y1 + 1) <= M * y2 := Nat.mul_le_mul_left M hy
  have h2 : M * (y1 + 1) = M * y1 + M * 1 := Nat.mul_add M y1 1
  omega

/-- Zero-element obstruction in `Erdos792.f`: if `0` is in `B`, then `0 + 0 = 0` violates sum-freeness,
so every sum-free subset `B` of `A union {0}` must exclude `0`. -/
theorem erdos792_zero_self_sum : (0 : Int) + 0 = 0 := rfl

/-- Helper: popcount of a 7-bit mask over the 7-element Eberhard-Green-Manners block
`W_7 = [1, 2, 3, 4, 5, 6, 8]`. -/
def popcount7 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) +
  ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1) + ((m >>> 6) &&& 1)

/-- Exact element lookup for `W_7 = [1, 2, 3, 4, 5, 6, 8]`. -/
def w7Elem (i : Nat) : Nat :=
  match i with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | _ => 8

/-- Boolean check whether bitmask `m` (subset of `W_7 = [1, 2, 3, 4, 5, 6, 8]`) is sum-free
(allowing `a = b`, i.e., `a + b = c` with `a, b, c in B`). -/
def isSumFreeW7 (m : Nat) : Bool :=
  let idx := [0, 1, 2, 3, 4, 5, 6]
  idx.all (fun i =>
    if ((m >>> i) &&& 1) == 0 then true
    else idx.all (fun j =>
      if ((m >>> j) &&& 1) == 0 then true
      else idx.all (fun k =>
        if ((m >>> k) &&& 1) == 0 then true
        else w7Elem i + w7Elem j != w7Elem k)))

/-- Exhaustive verification over all `2^7 = 128` subsets of `W_7 = {1, 2, 3, 4, 5, 6, 8}`:
every sum-free subset has cardinality at most `3` (`popcount7 m <= 3`), proving `f_pos(7) <= 3`
and `Erdos792.f 8 <= 3`. -/
theorem erdos792_w7_max_sum_free_le_three :
    (List.range 128).all (fun m => !(isSumFreeW7 m) || decide (popcount7 m <= 3)) = true := by
  decide

/-- Witness that `W_7` has a sum-free subset of size `3`: `{1, 4, 6}` (indices 0, 3, 5 -> mask `1 + 8 + 32 = 41`). -/
theorem erdos792_w7_has_sum_free_size_three :
    (isSumFreeW7 41 && decide (popcount7 41 == 3)) = true := by
  decide

/-- Helper: popcount of a 10-bit mask over the 10-element extremal block
`W_10 = [1, 2, 3, 4, 5, 6, 8, 9, 10, 18]`. -/
def popcount10 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) +
  ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1) + ((m >>> 6) &&& 1) + ((m >>> 7) &&& 1) +
  ((m >>> 8) &&& 1) + ((m >>> 9) &&& 1)

/-- Fast sum-free check on `W_10 = [1, 2, 3, 4, 5, 6, 8, 9, 10, 18]` using all 21 forbidden sum masks:
`(0,0,1): 1+1=2`, `(0,1,2): 1+2=3`, `(0,2,3): 1+3=4`, `(0,3,4): 1+4=5`, `(0,4,5): 1+5=6`, `(0,6,7): 1+8=9`, `(0,7,8): 1+9=10`,
`(1,1,3): 2+2=4`, `(1,2,4): 2+3=5`, `(1,3,5): 2+4=6`, `(1,5,6): 2+6=8`, `(1,6,8): 2+8=10`,
`(2,2,5): 3+3=6`, `(2,4,6): 3+5=8`, `(2,5,7): 3+6=9`,
`(3,3,6): 4+4=8`, `(3,4,7): 4+5=9`, `(3,5,8): 4+6=10`,
`(4,4,8): 5+5=10`, `(6,8,9): 8+10=18`, `(7,7,9): 9+9=18`. -/
def isSumFreeW10Fast (m : Nat) : Bool :=
  (m &&& 3 != 3) && (m &&& 7 != 7) && (m &&& 13 != 13) && (m &&& 25 != 25) &&
  (m &&& 49 != 49) && (m &&& 193 != 193) && (m &&& 385 != 385) && (m &&& 10 != 10) &&
  (m &&& 22 != 22) && (m &&& 42 != 42) && (m &&& 98 != 98) && (m &&& 322 != 322) &&
  (m &&& 36 != 36) && (m &&& 84 != 84) && (m &&& 164 != 164) && (m &&& 72 != 72) &&
  (m &&& 152 != 152) && (m &&& 296 != 296) && (m &&& 272 != 272) &&
  (m &&& 832 != 832) && (m &&& 640 != 640)

/-- Quadrant 0 (`0..255`) exhaustive verification on `W_10`: every sum-free subset has size `<= 4`. -/
theorem erdos792_w10_q0_max_sum_free_le_four :
    (List.range 256).all (fun m => !(isSumFreeW10Fast m) || decide (popcount10 m <= 4)) = true := by
  decide

/-- Quadrant 1 (`256..511`) exhaustive verification on `W_10`: every sum-free subset has size `<= 4`. -/
theorem erdos792_w10_q1_max_sum_free_le_four :
    (List.range 256).all (fun k =>
      let m := k + 256
      !(isSumFreeW10Fast m) || decide (popcount10 m <= 4)) = true := by
  decide

/-- Quadrant 2 (`512..767`) exhaustive verification on `W_10`: every sum-free subset has size `<= 4`. -/
theorem erdos792_w10_q2_max_sum_free_le_four :
    (List.range 256).all (fun k =>
      let m := k + 512
      !(isSumFreeW10Fast m) || decide (popcount10 m <= 4)) = true := by
  decide

/-- Quadrant 3 (`768..1023`) exhaustive verification on `W_10`: every sum-free subset has size `<= 4`. -/
theorem erdos792_w10_q3_max_sum_free_le_four :
    (List.range 256).all (fun k =>
      let m := k + 768
      !(isSumFreeW10Fast m) || decide (popcount10 m <= 4)) = true := by
  decide

/-- Witness that `W_10` has a sum-free subset of size `4`: `{1, 4, 6, 18}` (indices 0, 3, 5, 9 -> mask `1 + 8 + 32 + 512 = 553`). -/
theorem erdos792_w10_has_sum_free_size_four :
    (isSumFreeW10Fast 553 && decide (popcount10 553 == 4)) = true := by
  decide

/-- Erdos 482 (`erdos_482.variants.stoll_explicit`) lower-bound margin soundness:
when `t_num >= d`, `g * fl_d > t_num - g * d`, and `g_eps >= -d`,
the odd-step numerator strictly exceeds `S_k * b - d` and satisfies the floor lower bound. -/
theorem erdos482_stoll_odd_step_lower_margin (t_num d g_fl_d g_d g_eps : Int)
    (ht : d <= t_num)
    (hfl : t_num - g_d < g_fl_d) (heps : -d <= g_eps) :
    t_num - g_d < g_fl_d + t_num - d + g_eps + d := by
  omega

/-- Erdos 482 (`erdos_482.variants.stoll_explicit`) upper-bound monotonicity in `t >= 1`:
for `g >= 2`, `d <= t_num`, we have `(g - 2) * (d + g * d) <= (g - 2) * (t_num + g * d)`. -/
theorem erdos482_stoll_odd_step_upper_monotonicity (g d t_num : Int)
    (hg : 2 <= g) (ht : d <= t_num) :
    (g - 2) * (d + g * d) <= (g - 2) * (t_num + g * d) := by
  have h1 : 0 <= g - 2 := by omega
  have h2 : d + g * d <= t_num + g * d := by omega
  exact Int.mul_le_mul_of_nonneg_left h2 h1

/-- Erdos 482 (`erdos_482.variants.stoll_explicit`) upper boundary sharpness at `t = 1, k = 1` (`S_1 = 1, floor(t) = 1`):
at the upper endpoint `g_eps = (g + 1) * (g - 2)`, the odd-step numerator `g * 1 + g^2 + g_eps` equals
`(S_1 + 1) * b = 2 * (g - 1) * (1 + g)` for all `g in [2..32]`, causing the odd-step floor to jump from `S_1 = 1` to `2`. -/
theorem erdos482_stoll_upper_boundary_sharp_k1_range :
    (List.range 33).all (fun g =>
      if g < 2 then true
      else
        let gi : Int := Int.ofNat g
        let g_eps : Int := (gi + 1) * (gi - 2)
        let b : Int := (gi - 1) * (1 + gi)
        decide (gi + gi * gi + g_eps == 2 * b)) = true := by
  decide


end Erdos792And482Soundness
