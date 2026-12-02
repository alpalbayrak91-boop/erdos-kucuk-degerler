import Init

namespace Erdos482StollBoundary

/-- Integer-scaled algebraic identity underlying the lower floor bound of Stoll Theorem 1.3:
For any `t_num >= d`, `t_num - gd < g_fl_d`, `0 <= gd`, and `-d <= g_eps`,
we have `t_num - gd < g_fl_d + t_num + gd + g_eps`. -/
theorem stoll_odd_step_lower_bound (t_num d g_fl_d gd g_eps : Int)
    (ht : d <= t_num) (hgd : 0 <= gd)
    (hfl_hi : t_num - gd < g_fl_d) (heps : -d <= g_eps) :
    t_num - gd < g_fl_d + t_num + gd + g_eps := by
  omega

/-- Integer-scaled algebraic identity underlying the upper floor bound of Stoll Theorem 1.3:
For any `g >= 2` and `d <= t_num`, we have `(g - 2) * (d + g * d) <= (g - 2) * (t_num + g * d)`. -/
theorem stoll_odd_step_upper_bound (g d t_num : Int)
    (hg : 2 <= g) (ht : d <= t_num) :
    (g - 2) * (d + g * d) <= (g - 2) * (t_num + g * d) := by
  have h1 : 0 <= g - 2 := by omega
  have h2 : d + g * d <= t_num + g * d := by omega
  exact Int.mul_le_mul_of_nonneg_left h2 h1

/-- Boundary sharpness counterexample when `g_eps = (g + 1) * (g - 2)` at `t = 1` and `k = 1` (`S_1 = 1, floor(t) = 1`):
if `eps` reaches the upper endpoint `(g + 1) * (g - 2) / g` at `t = 1` and `k = 1`,
then `g * floor(t) + g^2 + g_eps = 2 * b = (S_1 + 1) * b` holds with equality for every base `g`.
Here proved universally over `Int` via ring expansion. -/
theorem stoll_upper_boundary_sharp_at_t_eq_one_k1 (g : Int) :
    g + g * g + (g * g - g - 2) = 2 * (g * g - 1) := by
  omega

end Erdos482StollBoundary
