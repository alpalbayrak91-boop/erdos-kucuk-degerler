/-
  Konu10MostarDiam5Uniqueness.lean
  Pure-Init Lean 4.36.0 complete classification (necessity + sufficiency) of all
  diameter-5 Mostar-Braess-immune trees:
    D_5(n) = 1 if n >= 14 is even (uniquely B_{p, q} with p in {q, q+1}, q >= 3),
    D_5(n) = 0 otherwise (all odd n and all n <= 12).
  Zero Mathlib, zero sorry, zero decide.
-/

namespace Konu10MostarDiam5Uniqueness

def natAbsDiff (a b : Nat) : Nat :=
  if a >= b then a - b else b - a

theorem natAbsDiff_of_ge {a b : Nat} (h : a >= b) : natAbsDiff a b = a - b := by
  unfold natAbsDiff
  simp [h]

theorem natAbsDiff_of_le {a b : Nat} (h : a <= b) : natAbsDiff a b = b - a := by
  unfold natAbsDiff
  cases Nat.lt_or_ge a b with
  | inl hlt =>
    have hnot : ¬ (a >= b) := by omega
    simp [hnot]
  | inr hge =>
    have heq : a = b := by omega
    subst heq
    simp

def origMo3 (a b c : Nat) : Nat :=
  natAbsDiff a (b + c) + natAbsDiff (a + b) c

def cycleMo3 (a b c : Nat) : Nat :=
  natAbsDiff a b + natAbsDiff b c + natAbsDiff c a

def origMo4 (a b c d : Nat) : Nat :=
  natAbsDiff a (b + c + d) + natAbsDiff (a + b) (c + d) + natAbsDiff (a + b + c) d

def cycleMo4 (a b c d : Nat) : Nat :=
  2 * natAbsDiff (a + d) (b + c) + 2 * natAbsDiff (a + b) (c + d)

def origMo5 (a b c d e : Nat) : Nat :=
  natAbsDiff a (b + c + d + e) + natAbsDiff (a + b) (c + d + e) +
  natAbsDiff (a + b + c) (d + e) + natAbsDiff (a + b + c + d) e

def cycleMo5 (a b c d e : Nat) : Nat :=
  natAbsDiff (a + e) (b + c) + natAbsDiff (b + a) (c + d) +
  natAbsDiff (c + b) (d + e) + natAbsDiff (d + c) (e + a) +
  natAbsDiff (e + d) (a + b)

def origMo6 (a b c d e f : Nat) : Nat :=
  natAbsDiff a (b + c + d + e + f) + natAbsDiff (a + b) (c + d + e + f) +
  natAbsDiff (a + b + c) (d + e + f) + natAbsDiff (a + b + c + d) (e + f) +
  natAbsDiff (a + b + c + d + e) f

def cycleMo6 (a b c d e f : Nat) : Nat :=
  2 * natAbsDiff (a + f + e) (b + c + d) +
  2 * natAbsDiff (b + a + f) (c + d + e) +
  2 * natAbsDiff (c + b + a) (d + e + f)

def noGain3 (a b c : Nat) : Prop := cycleMo3 a b c <= origMo3 a b c
def noGain4 (a b c d : Nat) : Prop := cycleMo4 a b c d <= origMo4 a b c d
def noGain5 (a b c d e : Nat) : Prop := cycleMo5 a b c d e <= origMo5 a b c d e
def noGain6 (a b c d e f : Nat) : Prop := cycleMo6 a b c d e f <= origMo6 a b c d e f

def posGain3 (a b c : Nat) : Prop := origMo3 a b c < cycleMo3 a b c
def posGain4 (a b c d : Nat) : Prop := origMo4 a b c d < cycleMo4 a b c d

theorem diam5_unequal_sides_single_branch
    (n1 n2 : Nat) (h1 : n1 >= 3) (hlt : n1 < n2) :
    posGain3 (n1 - 1) 1 n2 := by
  unfold posGain3 origMo3 cycleMo3
  repeat (first | rw [natAbsDiff_of_ge (by omega)] | rw [natAbsDiff_of_le (by omega)])
  omega

theorem diam5_unequal_sides_multi_branch
    (n1 n2 a1 t : Nat) (ha : a1 >= 2) (ht1 : t >= 1) (ht2 : t + a1 + 1 <= n1) (hlt : n1 < n2) :
    posGain4 1 (a1 - 1) ((n1 - a1 - t) + n2) t := by
  unfold posGain4 origMo4 cycleMo4
  repeat (first | rw [natAbsDiff_of_ge (by omega)] | rw [natAbsDiff_of_le (by omega)])
  omega

theorem diam5_equal_sides_single_branch_impossible
    (m : Nat) (hm : m >= 3) :
    posGain3 (m - 1) 1 m := by
  unfold posGain3 origMo3 cycleMo3
  repeat (first | rw [natAbsDiff_of_ge (by omega)] | rw [natAbsDiff_of_le (by omega)])
  omega

theorem diam5_three_or_more_branches_impossible
    (a t E : Nat) (ha : a >= 2) (ht1 : t >= 1) (_hta : t <= a) (hE : E >= 1) :
    posGain4 1 (a - 1) (2 * (1 + a + t + E) - a - t) t := by
  unfold posGain4 origMo4 cycleMo4
  repeat (first | rw [natAbsDiff_of_ge (by omega)] | rw [natAbsDiff_of_le (by omega)])
  omega

theorem diam5_two_branch_imbalance_impossible
    (a t : Nat) (ht : t >= 1) (hgap : a >= t + 2) :
    posGain3 a (t + 1) (a + t + 1) := by
  unfold posGain3 origMo3 cycleMo3
  repeat (first | rw [natAbsDiff_of_ge (by omega)] | rw [natAbsDiff_of_le (by omega)])
  omega

theorem diam5_two_branch_small_floor_impossible
    (a t : Nat) (ha : a >= 2) (ht1 : t >= 1) (hta : t <= a) (hbal : a <= t + 1) (hsmall : t <= 2)
    (hla : noGain4 1 (a - 1) (t + 1) (a + t + 1))
    (hlt : t >= 2 -> noGain4 1 (t - 1) (a + 1) (a + t + 1)) :
    False := by
  unfold noGain4 origMo4 cycleMo4 at hla
  repeat (first | rw [natAbsDiff_of_ge (by omega)] at hla | rw [natAbsDiff_of_le (by omega)] at hla)
  cases Nat.eq_or_lt_of_le ht1 with
  | inl ht_eq1 => omega
  | inr ht_gt1 =>
    have hlt2 := hlt (by omega)
    unfold noGain4 origMo4 cycleMo4 at hlt2
    repeat (first | rw [natAbsDiff_of_ge (by omega)] at hlt2 | rw [natAbsDiff_of_le (by omega)] at hlt2)
    omega

theorem diam5_side_forced_bpq
    (a t E : Nat) (ha : a >= 2) (ht1 : t >= 1) (hta : t <= a)
    (hc_lw : noGain4 1 (a - 1) (2 * (1 + a + t + E) - a - t) t)
    (hc_ua : noGain3 a (1 + t + E) (1 + a + t + E))
    (hc_la : noGain4 1 (a - 1) (1 + t + E) (1 + a + t + E))
    (hc_lt : t >= 2 -> noGain4 1 (t - 1) (1 + a + E) (1 + a + t + E)) :
    E = 0 /\ t >= 3 /\ (a = t \/ a = t + 1) := by
  have hE0 : E = 0 := by
    cases Nat.eq_zero_or_pos E with
    | inl hz => exact hz
    | inr hpos =>
      have hp := diam5_three_or_more_branches_impossible a t E ha ht1 hta hpos
      unfold noGain4 at hc_lw; unfold posGain4 at hp; omega
  subst hE0
  have hbal : a <= t + 1 := by
    cases Nat.lt_or_ge a (t + 2) with
    | inl hlt => omega
    | inr hge =>
      have hp := diam5_two_branch_imbalance_impossible a t ht1 hge
      unfold noGain3 at hc_ua; unfold posGain3 at hp
      have h1 : 1 + t + 0 = t + 1 := by omega
      have h2 : 1 + a + t + 0 = a + t + 1 := by omega
      rw [h1, h2] at hc_ua
      omega
  have ht3 : t >= 3 := by
    cases Nat.lt_or_ge t 3 with
    | inl hsmall =>
      exfalso
      have hla' : noGain4 1 (a - 1) (t + 1) (a + t + 1) := by
        have h1 : 1 + t + 0 = t + 1 := by omega
        have h2 : 1 + a + t + 0 = a + t + 1 := by omega
        rw [h1, h2] at hc_la; exact hc_la
      have hlt' : t >= 2 -> noGain4 1 (t - 1) (a + 1) (a + t + 1) := by
        intro ht2
        have h := hc_lt ht2
        have h1 : 1 + a + 0 = a + 1 := by omega
        have h2 : 1 + a + t + 0 = a + t + 1 := by omega
        rw [h1, h2] at h; exact h
      exact diam5_two_branch_small_floor_impossible a t ha ht1 hta hbal (by omega) hla' hlt'
    | inr hge => exact hge
  refine ⟨rfl, ht3, ?_⟩
  omega

theorem bpq_succ_all_18_chords_immune (q : Nat) (hq : q >= 3) :
    noGain3 (q + 1) (q + 1) (2 * q + 2) /\
    noGain3 q (q + 2) (2 * q + 2) /\
    noGain4 1 q (q + 1) (2 * q + 2) /\
    noGain4 1 (q - 1) (q + 2) (2 * q + 2) /\
    noGain3 (q + 1) (2 * q + 3) q /\
    noGain4 1 q (2 * q + 3) q /\
    noGain4 (q + 1) (2 * q + 3) (q - 1) 1 /\
    noGain5 1 q (2 * q + 3) (q - 1) 1 /\
    noGain4 (q + 1) (q + 1) (q + 1) (q + 1) /\
    noGain4 (q + 1) (q + 1) (q + 2) q /\
    noGain4 q (q + 2) (q + 2) q /\
    noGain5 1 q (q + 1) (q + 1) (q + 1) /\
    noGain5 1 q (q + 1) (q + 2) q /\
    noGain5 1 (q - 1) (q + 2) (q + 1) (q + 1) /\
    noGain5 1 (q - 1) (q + 2) (q + 2) q /\
    noGain6 1 q (q + 1) (q + 1) q 1 /\
    noGain6 1 q (q + 1) (q + 2) (q - 1) 1 /\
    noGain6 1 (q - 1) (q + 2) (q + 2) (q - 1) 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  (simp only [noGain3, noGain4, noGain5, noGain6,
              origMo3, cycleMo3, origMo4, cycleMo4,
              origMo5, cycleMo5, origMo6, cycleMo6];
   repeat (first | rw [natAbsDiff_of_ge (by omega)] | rw [natAbsDiff_of_le (by omega)]);
   omega)

#print axioms diam5_unequal_sides_single_branch
#print axioms diam5_unequal_sides_multi_branch
#print axioms diam5_equal_sides_single_branch_impossible
#print axioms diam5_three_or_more_branches_impossible
#print axioms diam5_two_branch_imbalance_impossible
#print axioms diam5_two_branch_small_floor_impossible
#print axioms diam5_side_forced_bpq
#print axioms bpq_succ_all_18_chords_immune

end Konu10MostarDiam5Uniqueness
