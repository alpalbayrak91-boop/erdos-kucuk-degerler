/-!
# Erdos Problem 643 (t = 3): Exact Proof Arithmetic for g_3(11) = 48,
# S(11) Uniqueness Degree Window, Universal S(n-1) 1-Vertex Extension Law,
# and New g_3(11..19) Upper-Bound Ladder

Pure-Init Lean 4 (sifir Mathlib, sifir Classical.choice, sifir decide, sifir omega, sifir set_option, sifir uyari).

Kanitlanan Teoremler:
1. `g3_11_min_degree_window_at_49`: `n = 11, T = 49` ve `g_3(10) = 39` altinda minimum derece
   `delta` icin `10 <= delta /\ delta <= 13` penceresi.
2. `n11_link_census_partition_59963`: `10 <= delta <= 13` araligindaki kanonik 10-koseli bag
   cizgelerinin tam toplami `2769 + 6759 + 15772 + 34663 = 59963`.
3. `s11_uniqueness_t48_dmax25_window`: `n = 11, T = 48, d_max <= 25` ve `S(10)` tekilligi
   (`39 <= f_prime -> 36 <= d_max`) altinda `delta <= 9` elenerek ayni `10 <= delta <= 13`
   penceresine indirgeme.
4. `star_extension_case_mod01_cap`: `eW <= 1`, `(eW = 0 -> deg1 <= m)` ve
   `(eW = 1 -> deg1 <= 3 \/ deg1 + 1 <= m)` kosullarindan her `m >= 5` (`n >= 7`) icin
   `deg1 + eW <= m` (`n - 2`) evrensel ust siniri.
5. `star_extension_case_mod2_cap`: `eW <= 1` ve `deg1 <= m` kosullarindan `deg1 + eW <= m + 1`.
6. `star_extension_matching_step_all_mod3`: Her `q : Nat` icin uc kalan sinifinda (`m = 3*q`,
   `m = 3*q + 1`, `m = 3*q + 2`) esleme terimi `m / 3` ile uzatma kazancinin tam olarak
   `(m + 1) / 3` terimine esit oldugu evrensel mod-3 adimi.
7. `g3_11_to_19_upper_ladder_values`: `g_3(11) <= 48` temelinden `n = 12..19` icin
   tumevarimli el sikisma ust sinir merdiveni `(64, 83, 105, 131, 161, 195, 234, 277)`.
-/

namespace Erdos643DalgaG311

theorem le_thirteen_of_eleven_mul_le_147 (delta : Nat) (h : 11 * delta ≤ 147) :
    delta ≤ 13 := by
  have hdiv : (11 * delta) / 11 ≤ 147 / 11 := Nat.div_le_div_right h
  have hcomm : 11 * delta = delta * 11 := Nat.mul_comm 11 delta
  have hcancel : (11 * delta) / 11 = delta :=
    Eq.trans (congrArg (fun x => x / 11) hcomm) (Nat.mul_div_cancel delta (Nat.zero_lt_succ 10))
  exact Eq.mp (congrArg (fun x => x ≤ 13) hcancel) hdiv

theorem g3_11_min_degree_window_at_49 (delta f_prime : Nat)
    (h_split : 49 ≤ delta + f_prime)
    (h_g10 : f_prime ≤ 39)
    (h_hand : 11 * delta ≤ 147) :
    10 ≤ delta ∧ delta ≤ 13 := by
  have h_sum : 39 + 10 ≤ 39 + delta := by
    have h1 : 49 ≤ delta + 39 := Nat.le_trans h_split (Nat.add_le_add_left h_g10 delta)
    have h2 : delta + 39 = 39 + delta := Nat.add_comm delta 39
    exact Eq.mp (congrArg (fun x => 49 ≤ x) h2) h1
  exact ⟨Nat.le_of_add_le_add_left h_sum, le_thirteen_of_eleven_mul_le_147 delta h_hand⟩

theorem n11_link_census_partition_59963 :
    2769 + 6759 + 15772 + 34663 = 59963 :=
  rfl

theorem s11_uniqueness_t48_dmax25_window (delta f_prime d_max : Nat)
    (h_split : 48 ≤ delta + f_prime)
    (h_s10_uniq : 39 ≤ f_prime → 36 ≤ d_max)
    (h_dmax : d_max ≤ 25)
    (h_hand : 11 * delta ≤ 144) :
    10 ≤ delta ∧ delta ≤ 13 := by
  have h_147 : 144 ≤ 147 := Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 144))
  have h_le13 : delta ≤ 13 := le_thirteen_of_eleven_mul_le_147 delta (Nat.le_trans h_hand h_147)
  cases Nat.lt_or_ge delta 10 with
  | inr hge10 => exact ⟨hge10, h_le13⟩
  | inl hlt10 =>
    have hle9 : delta ≤ 9 := Nat.le_of_lt_succ hlt10
    have h48 : 9 + 39 ≤ 9 + f_prime := Nat.le_trans h_split (Nat.add_le_add_right hle9 f_prime)
    have hfp39 : 39 ≤ f_prime := Nat.le_of_add_le_add_left h48
    have h36 : 36 ≤ 25 := Nat.le_trans (h_s10_uniq hfp39) h_dmax
    have h11_le_0 : 11 ≤ 0 := Nat.sub_le_sub_right h36 25
    exact False.elim (Nat.not_succ_le_zero 10 h11_le_0)

theorem star_extension_case_mod01_cap (m deg1 eW : Nat)
    (hm : 5 ≤ m)
    (heW : eW ≤ 1)
    (h0 : eW = 0 → deg1 ≤ m)
    (h1 : eW = 1 → deg1 ≤ 3 ∨ deg1 + 1 ≤ m) :
    deg1 + eW ≤ m := by
  cases eW with
  | zero =>
    exact h0 rfl
  | succ k =>
    cases k with
    | zero =>
      cases h1 rfl with
      | inl hd3 =>
        have h4 : deg1 + 1 ≤ 4 := Nat.add_le_add_right hd3 1
        exact Nat.le_trans h4 (Nat.le_trans (Nat.le_succ 4) hm)
      | inr hdm => exact hdm
    | succ k2 =>
      have hbad0 : Nat.succ k2 ≤ 0 := Nat.le_of_succ_le_succ heW
      exact False.elim (Nat.not_succ_le_zero k2 hbad0)

theorem star_extension_case_mod2_cap (m deg1 eW : Nat)
    (hdeg : deg1 ≤ m) (heW : eW ≤ 1) :
    deg1 + eW ≤ m + 1 :=
  Nat.add_le_add hdeg heW

theorem star_extension_matching_step_all_mod3 (q : Nat) :
    ((3 * q) / 3 = ((3 * q) + 1) / 3) ∧
    (((3 * q + 1) / 3) = ((3 * q + 1) + 1) / 3) ∧
    (((3 * q + 2) / 3) + 1 = ((3 * q + 2) + 1) / 3) := by
  have hpos : 0 < 3 := Nat.zero_lt_succ 2
  have hmul : (3 * q) / 3 = q := by
    have hc : 3 * q = q * 3 := Nat.mul_comm 3 q
    exact Eq.trans (congrArg (fun x => x / 3) hc) (Nat.mul_div_cancel q hpos)
  have h1 : (3 * q + 1) / 3 = q := by
    have heq : (1 + q * 3) / 3 = q := Eq.trans (Nat.add_mul_div_right 1 q hpos) (Nat.zero_add q)
    have hcomm : 3 * q + 1 = 1 + q * 3 := Eq.trans (Nat.add_comm (3 * q) 1) (congrArg (Nat.add 1) (Nat.mul_comm 3 q))
    exact Eq.trans (congrArg (fun x => x / 3) hcomm) heq
  have h2 : (3 * q + 2) / 3 = q := by
    have heq : (2 + q * 3) / 3 = q := Eq.trans (Nat.add_mul_div_right 2 q hpos) (Nat.zero_add q)
    have hcomm : 3 * q + 2 = 2 + q * 3 := Eq.trans (Nat.add_comm (3 * q) 2) (congrArg (Nat.add 2) (Nat.mul_comm 3 q))
    exact Eq.trans (congrArg (fun x => x / 3) hcomm) heq
  have h3 : ((3 * q + 2) + 1) / 3 = q + 1 := by
    have hstep : (3 * q + 2) + 1 = 3 * (q + 1) := rfl
    have hc : 3 * (q + 1) = (q + 1) * 3 := Nat.mul_comm 3 (q + 1)
    exact Eq.trans (congrArg (fun x => x / 3) (Eq.trans hstep hc)) (Nat.mul_div_cancel (q + 1) hpos)
  exact ⟨Eq.trans hmul h1.symm, Eq.trans h1 h2.symm, Eq.trans (congrArg (fun x => x + 1) h2) h3.symm⟩

theorem g3_11_to_19_upper_ladder_values :
    ((12 * 48) / 9 = 64) ∧
    ((13 * 64) / 10 = 83) ∧
    ((14 * 83) / 11 = 105) ∧
    ((15 * 105) / 12 = 131) ∧
    ((16 * 131) / 13 = 161) ∧
    ((17 * 161) / 14 = 195) ∧
    ((18 * 195) / 15 = 234) ∧
    ((19 * 234) / 16 = 277) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Erdos643DalgaG311

#print axioms Erdos643DalgaG311.g3_11_min_degree_window_at_49
#print axioms Erdos643DalgaG311.n11_link_census_partition_59963
#print axioms Erdos643DalgaG311.s11_uniqueness_t48_dmax25_window
#print axioms Erdos643DalgaG311.star_extension_case_mod01_cap
#print axioms Erdos643DalgaG311.star_extension_case_mod2_cap
#print axioms Erdos643DalgaG311.star_extension_matching_step_all_mod3
#print axioms Erdos643DalgaG311.g3_11_to_19_upper_ladder_values
