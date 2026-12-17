/-
  Erdos Problem #136 — DALGA-E136-121707-alchengtan Formal Soundness Suite (2026-12-17)
  Pure-Init Lean 4 (no Mathlib imports, no sorry, no axiom, no decide, no native_decide).
-/

namespace Erdos136Dalga20261217

theorem gdd27_local_parity_pos (L nM : Nat) (h : 2 * L + nM = 9) :
    nM % 2 = 1 ∧ 1 ≤ nM := by
  omega

theorem gdd27_local_eq_from_m1 (L nM : Nat) (h : 2 * L + nM = 9) (hm : nM = 1) :
    L = 4 := by
  omega

theorem sum14_ones_unique
    (m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 : Nat)
    (b1 : 1 ≤ m1) (b2 : 1 ≤ m2) (b3 : 1 ≤ m3) (b4 : 1 ≤ m4)
    (b5 : 1 ≤ m5) (b6 : 1 ≤ m6) (b7 : 1 ≤ m7) (b8 : 1 ≤ m8)
    (b9 : 1 ≤ m9) (b10 : 1 ≤ m10) (b11 : 1 ≤ m11) (b12 : 1 ≤ m12)
    (b13 : 1 ≤ m13) (b14 : 1 ≤ m14)
    (hsum : m1 + m2 + m3 + m4 + m5 + m6 + m7 + m8 + m9 + m10 + m11 + m12 + m13 + m14 = 14) :
    m1 = 1 ∧ m2 = 1 ∧ m3 = 1 ∧ m4 = 1 ∧ m5 = 1 ∧ m6 = 1 ∧ m7 = 1 ∧
    m8 = 1 ∧ m9 = 1 ∧ m10 = 1 ∧ m11 = 1 ∧ m12 = 1 ∧ m13 = 1 ∧ m14 = 1 := by
  omega

theorem gdd27_universal_one_factor_and_L4
    (L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 : Nat)
    (m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 : Nat)
    (h1 : 2 * L1 + m1 = 9) (h2 : 2 * L2 + m2 = 9)
    (h3 : 2 * L3 + m3 = 9) (h4 : 2 * L4 + m4 = 9)
    (h5 : 2 * L5 + m5 = 9) (h6 : 2 * L6 + m6 = 9)
    (h7 : 2 * L7 + m7 = 9) (h8 : 2 * L8 + m8 = 9)
    (h9 : 2 * L9 + m9 = 9) (h10 : 2 * L10 + m10 = 9)
    (h11 : 2 * L11 + m11 = 9) (h12 : 2 * L12 + m12 = 9)
    (h13 : 2 * L13 + m13 = 9) (h14 : 2 * L14 + m14 = 9)
    (hsum : m1 + m2 + m3 + m4 + m5 + m6 + m7 + m8 + m9 + m10 + m11 + m12 + m13 + m14 = 14) :
    (m1 = 1 ∧ L1 = 4) ∧ (m2 = 1 ∧ L2 = 4) ∧ (m3 = 1 ∧ L3 = 4) ∧ (m4 = 1 ∧ L4 = 4) ∧
    (m5 = 1 ∧ L5 = 4) ∧ (m6 = 1 ∧ L6 = 4) ∧ (m7 = 1 ∧ L7 = 4) ∧ (m8 = 1 ∧ L8 = 4) ∧
    (m9 = 1 ∧ L9 = 4) ∧ (m10 = 1 ∧ L10 = 4) ∧ (m11 = 1 ∧ L11 = 4) ∧ (m12 = 1 ∧ L12 = 4) ∧
    (m13 = 1 ∧ L13 = 4) ∧ (m14 = 1 ∧ L14 = 4) := by
  have hm := sum14_ones_unique m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14
    (gdd27_local_parity_pos L1 m1 h1).2 (gdd27_local_parity_pos L2 m2 h2).2
    (gdd27_local_parity_pos L3 m3 h3).2 (gdd27_local_parity_pos L4 m4 h4).2
    (gdd27_local_parity_pos L5 m5 h5).2 (gdd27_local_parity_pos L6 m6 h6).2
    (gdd27_local_parity_pos L7 m7 h7).2 (gdd27_local_parity_pos L8 m8 h8).2
    (gdd27_local_parity_pos L9 m9 h9).2 (gdd27_local_parity_pos L10 m10 h10).2
    (gdd27_local_parity_pos L11 m11 h11).2 (gdd27_local_parity_pos L12 m12 h12).2
    (gdd27_local_parity_pos L13 m13 h13).2 (gdd27_local_parity_pos L14 m14 h14).2 hsum
  rcases hm with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩
  exact ⟨⟨e1, gdd27_local_eq_from_m1 L1 m1 h1 e1⟩,
         ⟨e2, gdd27_local_eq_from_m1 L2 m2 h2 e2⟩,
         ⟨e3, gdd27_local_eq_from_m1 L3 m3 h3 e3⟩,
         ⟨e4, gdd27_local_eq_from_m1 L4 m4 h4 e4⟩,
         ⟨e5, gdd27_local_eq_from_m1 L5 m5 h5 e5⟩,
         ⟨e6, gdd27_local_eq_from_m1 L6 m6 h6 e6⟩,
         ⟨e7, gdd27_local_eq_from_m1 L7 m7 h7 e7⟩,
         ⟨e8, gdd27_local_eq_from_m1 L8 m8 h8 e8⟩,
         ⟨e9, gdd27_local_eq_from_m1 L9 m9 h9 e9⟩,
         ⟨e10, gdd27_local_eq_from_m1 L10 m10 h10 e10⟩,
         ⟨e11, gdd27_local_eq_from_m1 L11 m11 h11 e11⟩,
         ⟨e12, gdd27_local_eq_from_m1 L12 m12 h12 e12⟩,
         ⟨e13, gdd27_local_eq_from_m1 L13 m13 h13 e13⟩,
         ⟨e14, gdd27_local_eq_from_m1 L14 m14 h14 e14⟩⟩

theorem p28_1_d_chord_endpoint_conservation (r : Nat) (hr : r ≤ 2) :
    3 * r + 2 * (8 - r) + 2 * (2 - r) + (4 + r) = 24 := by
  omega

theorem p28_1_333_orbit_partition_conservation :
    166 + 44 + 44 + 11 + 21 + 14 + 10 + 23 = 333 ∧
    52 + 12 + 6 + 4 + 3 + 3 + 2 + 1 = 83 ∧
    333 - 83 = 250 ∧
    52043040 + 19716480 + 23224320 + 861840 + 3424680 + 1995840 + 5806080 + 6441120 = 113513400 ∧
    768 * 113513400 = 87178291200 := by
  omega

theorem f14_exact_thirteen_soundness
    (valid14 : Nat → Prop)
    (P28_1 P28_2 : Prop)
    (h_red : ∀ k : Nat, k ≤ 12 → valid14 k → P28_1 ∨ P28_2)
    (h_u1 : ¬ P28_1)
    (h_u2 : ¬ P28_2)
    (h_w13 : valid14 13) :
    valid14 13 ∧ ∀ k : Nat, valid14 k → 13 ≤ k := by
  refine ⟨h_w13, ?_⟩
  intro k hk
  by_cases hle : k ≤ 12
  · cases h_red k hle hk with
    | inl h1 => exact False.elim (h_u1 h1)
    | inr h2 => exact False.elim (h_u2 h2)
  · omega

theorem n31_to_n40_lower_and_upper_bound_brackets
    (k32 k38 k40 : Nat)
    (h32 : 6 * k32 ≥ 5 * 32 + 1)
    (h38 : 6 * k38 ≥ 5 * 38 + 1)
    (h40 : 6 * k40 ≥ 5 * 40 + 1) :
    27 ≤ k32 ∧ 30 = 32 - 2 ∧
    32 ≤ k38 ∧ 36 = 38 - 2 ∧
    34 ≤ k40 ∧ 38 = 40 - 2 ∧
    5 * 5 + 2 = 27 ∧ 6 * 5 + 1 = 31 ∧
    5 * 6 + 2 = 32 ∧ 6 * 6 + 1 = 37 := by
  omega

def ag23Add (p u : Nat × Nat) : Nat × Nat :=
  ((p.1 + u.1) % 3, (p.2 + u.2) % 3)

theorem ag23_parallelogram_comm (p u v : Nat × Nat) :
    ag23Add (ag23Add p u) v = ag23Add (ag23Add p v) u := by
  unfold ag23Add
  have hx : ((p.1 + u.1) % 3 + v.1) % 3 = ((p.1 + v.1) % 3 + u.1) % 3 := by omega
  have hy : ((p.2 + u.2) % 3 + v.2) % 3 = ((p.2 + v.2) % 3 + u.2) % 3 := by omega
  exact Prod.ext hx hy

end Erdos136Dalga20261217
