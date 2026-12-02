import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic

namespace SparseRulerTradeoff

def wichmannLength (r s : ℕ) : ℕ := 4 * r + s + 2

def wichmannSum (r s : ℕ) : ℕ := 4 * r * (r + s + 2) + 3 * (s + 1)

theorem wichmann_isosegment_length_eq (r s : ℕ) :
    wichmannLength r (s + 4) = wichmannLength (r + 1) s := by
  unfold wichmannLength
  omega

theorem wichmann_isosegment_sum_balance (r s : ℕ) :
    wichmannSum (r + 1) s + 8 * r = wichmannSum r (s + 4) + 4 * s := by
  unfold wichmannSum
  ring

theorem wichmann_sum_strict_lt_of_two_r_lt_s (r s : ℕ) (h : 2 * r < s) :
    wichmannSum r (s + 4) < wichmannSum (r + 1) s := by
  have hbal := wichmann_isosegment_sum_balance r s
  omega

theorem wichmann_sum_strict_lt_of_s_lt_two_r (r s : ℕ) (h : s < 2 * r) :
    wichmannSum (r + 1) s < wichmannSum r (s + 4) := by
  have hbal := wichmann_isosegment_sum_balance r s
  omega

end SparseRulerTradeoff
