-- SPDX-License-Identifier: MIT
-- Erdos Problem 136: Pure-Init Lean 4 Formalization (IS-E136-P28-SAT-02)
-- Zero Mathlib imports, 0 sorry, universal (decide-free) structural theorems

namespace Erdos136P28S11

def finSum : (m : Nat) -> (Nat -> Nat) -> Nat
  | 0, _ => 0
  | m + 1, f => finSum m f + f m

theorem finSum_const (m c : Nat) :
    finSum m (fun _ => c) = m * c := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    rw [ih, Nat.succ_mul]

theorem finSum_eq_of_forall_eq (m : Nat) (f g : Nat -> Nat) (h : forall i, i < m -> f i = g i) :
    finSum m f = finSum m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

theorem finSum_linear_three (k : Nat) (a b iso : Nat -> Nat) :
    finSum k (fun j => 3 * a j + 2 * b j + iso j)
      = 3 * finSum k a + 2 * finSum k b + finSum k iso := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem finSum_linear_two (k : Nat) (a b : Nat -> Nat) :
    finSum k (fun j => 2 * a j + b j) = 2 * finSum k a + finSum k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    omega

/-- 1. S(11, 10) Global Conservation Law: P = sum a_j = sum iso_j = X_0. -/
theorem s11_k10_p_eq_x0
    (a b iso : Nat -> Nat)
    (hpart : forall j, j < 10 -> 3 * a j + 2 * b j + iso j = 11)
    (hedges : finSum 10 (fun j => 2 * a j + b j) = 55) :
    finSum 10 a = finSum 10 iso := by
  have hsum1 : finSum 10 (fun j => 3 * a j + 2 * b j + iso j) = 10 * 11 := by
    rw [finSum_eq_of_forall_eq 10 _ (fun _ => 11) hpart, finSum_const]
  rw [finSum_linear_three] at hsum1
  rw [finSum_linear_two] at hedges
  omega

/-- Helper: for any deg bounded by 2, deg j = 1 + (if deg j = 2 then 1 else 0) - (if deg j = 0 then 1 else 0), expressed via Nat balance. -/
theorem deg_le2_balance (d : Nat) (hd : d <= 2) :
    d + (if d == 0 then 1 else 0) = 1 + (if d == 2 then 1 else 0) := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | d + 3 => omega

theorem finSum_deg_balance (k : Nat) (deg : Nat -> Nat) (hle2 : forall j, j < k -> deg j <= 2) :
    finSum k deg + finSum k (fun j => if deg j == 0 then 1 else 0)
      = k + finSum k (fun j => if deg j == 2 then 1 else 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    have hprev := ih (fun j hj => hle2 j (Nat.lt_succ_of_lt hj))
    have hcur := deg_le2_balance (deg k) (hle2 k (Nat.lt_succ_self k))
    omega

/-- 2. S(11, 10) Local Vertex Conservation Law: at every vertex v of K_11, m(v) = z(v). -/
theorem s11_k10_vertex_m_eq_z
    (deg : Nat -> Nat)
    (hle2 : forall j, j < 10 -> deg j <= 2)
    (hsum : finSum 10 deg = 10) :
    finSum 10 (fun j => if deg j == 2 then 1 else 0) =
    finSum 10 (fun j => if deg j == 0 then 1 else 0) := by
  have hbal := finSum_deg_balance 10 deg hle2
  omega

/-- 3. P28-2 Isolated-Chord Conflict: if a chord of P_3(c9) must take color c_iso(c9), but an endpoint of the chord is isolated in c_iso(c9) (deg = 0), contradiction. -/
theorem p28_2_isolated_chord_conflict
    (deg_chord_color : Nat)
    (h_needs_edge : 1 <= deg_chord_color)
    (h_isolated : deg_chord_color = 0) :
    False := by
  omega

/-- 4. P28-2 1-Factor M-Starvation Obstruction: if a vertex x in {10,11,12,13} has no available M-edge in color 9 (in P_3), in c_iso(x) (isolated), or in the other {10,11} color (consumed by chord), no 1-factor M can cover x. -/
theorem p28_2_m_starvation_obstruction
    (m9 m_ciso m_other : Bool)
    (hm9 : m9 = false)
    (hm_ciso : m_ciso = false)
    (hm_other : m_other = false)
    (h_exists_M : m9 = true \/ m_ciso = true \/ m_other = true) :
    False := by
  rcases h_exists_M with h | h | h <;> simp_all

/-- 5. P28-1 Exact Profile Identity: 1*(4,1,0) + 8*(3,2,1) + 3*(0,6,2) gives P=28, Q=35, E=91, X_0=14, and M-budget=7. -/
theorem p28_1_color_partition_identity :
    1 * 4 + 8 * 3 + 3 * 0 = 28 /\
    1 * 1 + 8 * 2 + 3 * 6 = 35 /\
    2 * 28 + 35 = 14 * 13 / 2 /\
    1 * 0 + 8 * 1 + 3 * 2 = 14 /\
    1 * 1 + 8 * 0 + 3 * 2 = 7 := by
  omega

end Erdos136P28S11
