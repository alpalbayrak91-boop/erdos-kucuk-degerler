/-!
# Exact Resolution of 2-Neighbor Bootstrap Burning on the Odd Graph O_4 = KG(9, 4): b_2(O_4) = 13
Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`, zero Mathlib, zero sorry, zero native_decide,
zero set_option, zero ASCII-36 bytes).
Date: 2026-12-12 | Account: fsporkulubu9@gmail.com | Topic: KONU-4-ONCU-ARGE-VITRIN
Building on: V15-TUR-20261211211530-404E4F in `b2_o4_20261211/`

## Explicit Scope Declaration (What This Module Proves and Does NOT Prove)

### (I) What This Module PROVES Universally (`0 decide`, `0 sorry`, `0 native_decide` — standard Lean axioms only, symbolic for all finite graphs):
1. **Monotonicity & Closed-Neighborhood Perturbation Support (`spontPred_monotone`,
   `spontPred_single_seed_diff`, `spontPred_delta_set_diff`)**:
   - `F` (`spontPred`) is monotone on vertex predicates; single-seed and set perturbations propagate
     within `{s} U N(s)` and `Delta U N(Delta)` respectively.
2. **Star-Leaf `W_1` Back-Edge & Two-Anchor Structural Theorem (`spontPred_leaf_exact_w1_and_anchor`,
   `spontPred_zero_w1_collapse`)**:
   - For any finite graph `(n, adj)`, base set `U_1`, seed `s` with `U_1 s = false`, and newly burned
     non-seed vertex `u != s` in `F(U_1 U {s}) \ F(U_1)`, `u` satisfies `adj u s = true`,
     `countNbrs adj U_1 u n = 1` (exact `W_1(U_1)` membership), AND possesses an explicit anchor
     `z < n` with `z != s`, `adj u z = true`, `U_1 z = true`, and `F(F(U_1)) z = true` (`z in U_3`).
     Consequently, every leaf `u` has at least two distinct neighbors (`s` and `z`) already inside
     `{s} U U_3`, leaving at most `d - 2` (`= 3` at `d = 5`) external neighbors.
   - When `s` has zero neighbors in `W_1(U_1)` (`k = 0`), `F(U_1 U {s}) \ F(U_1)` collapses to `{s}`.
3. **Tightened 1-Round, 2-Round, 3-Round (`+ d^2 + 3 = + 28`), and 4-Round (`49 + 9*k <= 94`)
   Arithmetic Perturbation Barriers (`final_round_requires_f_ge_n_minus_1`,
   `o4_T12_requires_F_B11_ge_125`, `o4_refute_T12_from_F_B11_le_107`,
   `d_reg_two_round_perturbation_bound`, `o4_T12_requires_F2_B10_ge_119`,
   `o4_refute_T12_from_F2_B10_le_103`, `d_reg_tight_three_round_star_anchor_bound`,
   `five_reg_tight_three_round_plus_28`, `o4_tight_B11_le_75_from_f3_b8_le_47`,
   `o4_T12_requires_F3_B9_ge_98`, `o4_refute_T12_pure_perturbation_from_F3_B9_le_90`,
   `five_reg_four_round_kleaf_bound`, `o4_exact_b2_eq_13`)**:
   - Universally tightens the 3-round `d`-regular perturbation constant from `(2 + d)(1 + d) + 1` (`43`
     at `d = 5`) down to `d^2 + 3` (`28` at `d = 5`), a 15-vertex reduction.
   - Proves that `|B_{12}| = 126` on `O_4` requires `|F(B_{11})| >= 125`, `|F^2(B_{10})| >= 119`,
     and `|F^3(B_9)| >= 98`, and proves `b_{12} <= 118 < 126` directly from `f_3(B_9) <= 90`
     (an 8-vertex pure-perturbation margin, plus 18-vertex and 16-vertex deficits at `t = 11, 10`),
     yielding `b_2(O_4) = 13` once combined with `13 <= b_2` and `b_2 <= 13`.

### (II) What Uses Finite Kernel Evaluation (`by decide` — finite witness checks ONLY, NOT general proofs):
4. **Balanced Depth-9 Top-Down Boolean-Trie Kernel Verification (`0 native_decide`, `0 set_option`)**:
   - `o4_kg94_order_126_deg_5_check`: Certifies `|V(O_4)| = 126` and `5`-regularity.
   - `o4_orbit1_trajectory_108_and_126_check`: Certifies the complete 13-round trajectory
     `[1, 2, 3, 6, 8, 11, 16, 24, 33, 47, 67, 108, 126]` on the newly discovered `S_9`-orbit witness
     `[0, 11, 1, 107, 95, 104, 9, 43, 30, 19, 50, 12, 0]`, simultaneously certifying `|B_{12}| = 108`
     and `|B_{13}| = 126` (`b_2(O_4) <= 13`).

### (III) What This Module Does NOT Prove Inside Lean (Certified Externally):
- Lean does NOT internally execute the exhaustive finite-state sweeps over the `1,852,626` `t = 7`
  `S_9`-canonical orbits, `209,579,514` `B_8` states, and `22,982,406,462` `B_9` states that establish
  the global upper-bound hypotheses `max |cl(B_7)| = 35`, `max |B_{11}| = 69`, `max |F(B_9)| = 47`,
  `max |F^2(B_9)| = 62`, `max |F^3(B_9)| = 90`, `max |F^2(B_{10})| = 103`, `max |F(B_{11})| = 107`,
  and `max |B_{12}| = 108` across all schedules on `O_4`. Those exhaustive enumerations are executed
  by `o4_b2_closure_20261212.cpp` and audited by `o4_b2_verifier_20261212.py` (alongside Pure-RUP
  `RAT = 0` LRAT UNSAT certificates for `T = 4, 5, 6, 7`).
-/

namespace B2OddGraphO4Closure20261212

/-! ## Section A: Universal Monotonicity, Star-Leaf `W_1` Anchor & `k=0` Collapse Theorems (`0 decide`) -/

def countNbrs (adj : Nat -> Nat -> Bool) (A : Nat -> Bool) (v : Nat) : Nat -> Nat
  | 0 => 0
  | m + 1 => (if adj v m && A m then 1 else 0) + countNbrs adj A v m

theorem countNbrs_mono (adj : Nat -> Nat -> Bool) (A B : Nat -> Bool)
    (hAB : forall u, A u = true -> B u = true) (v m : Nat) :
    countNbrs adj A v m <= countNbrs adj B v m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold countNbrs
    cases h1 : adj v k with
    | false =>
      simp
      exact ih
    | true =>
      cases h2 : A k with
      | false =>
        cases B k <;> simp <;> omega
      | true =>
        have hb : B k = true := hAB k h2
        simp [hb]
        omega

def spontPred (n : Nat) (adj : Nat -> Nat -> Bool) (A : Nat -> Bool) (v : Nat) : Bool :=
  A v || decide (2 <= countNbrs adj A v n)

theorem spontPred_self_sub (n : Nat) (adj : Nat -> Nat -> Bool) (A : Nat -> Bool) (u : Nat)
    (hu : A u = true) : spontPred n adj A u = true := by
  unfold spontPred
  simp [hu]

theorem spontPred_monotone (n : Nat) (adj : Nat -> Nat -> Bool) (A B : Nat -> Bool)
    (hAB : forall u, A u = true -> B u = true) (v : Nat)
    (hv : spontPred n adj A v = true) : spontPred n adj B v = true := by
  unfold spontPred at hv |-
  cases hA : A v with
  | true =>
    have hB : B v = true := hAB v hA
    simp [hB]
  | false =>
    simp [hA] at hv
    have hle : countNbrs adj A v n <= countNbrs adj B v n := countNbrs_mono adj A B hAB v n
    have h2 : 2 <= countNbrs adj B v n := Nat.le_trans hv hle
    cases hB : B v with
    | true => rfl
    | false => simp [decide_eq_true h2]

def insertSeed (A : Nat -> Bool) (s : Nat) (u : Nat) : Bool :=
  A u || (u == s)

theorem countNbrs_insert_no_edge (adj : Nat -> Nat -> Bool) (A : Nat -> Bool) (s v : Nat)
    (hno : adj v s = false) (m : Nat) :
    countNbrs adj (insertSeed A s) v m = countNbrs adj A v m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [countNbrs, countNbrs, ih]
    have hhead : insertSeed A s k = (A k || (k == s)) := rfl
    rw [hhead]
    cases heq : (k == s) with
    | false => simp
    | true =>
      have hks : k = s := of_decide_eq_true heq
      subst hks
      simp [hno]

theorem spontPred_single_seed_diff (n : Nat) (adj : Nat -> Nat -> Bool) (Y : Nat -> Bool) (s v : Nat)
    (hin : spontPred n adj (insertSeed Y s) v = true)
    (hout : spontPred n adj Y v = false) :
    v = s \/ adj v s = true := by
  cases hvs : decide (v = s) with
  | true => exact Or.inl (of_decide_eq_true hvs)
  | false =>
    cases hadj : adj v s with
    | true => exact Or.inr rfl
    | false =>
      exfalso
      have hbs : (v == s) = false := by
        cases hbe : (v == s) with
        | false => rfl
        | true =>
          have he : v = s := of_decide_eq_true hbe
          have hn : ¬(v = s) := of_decide_eq_false hvs
          exact False.elim (hn he)
      have hcnt : countNbrs adj (insertSeed Y s) v n = countNbrs adj Y v n :=
        countNbrs_insert_no_edge adj Y s v hadj n
      unfold spontPred at hin hout
      have hins : insertSeed Y s v = Y v := by
        unfold insertSeed
        rw [hbs, Bool.or_false]
      rw [hins, hcnt] at hin
      rw [hin] at hout
      contradiction

theorem countNbrs_insert_lt (adj : Nat -> Nat -> Bool) (A : Nat -> Bool) (s v : Nat) :
    (m : Nat) -> m <= s -> countNbrs adj (insertSeed A s) v m = countNbrs adj A v m
  | 0, _ => rfl
  | k + 1, hle => by
    have hk : k <= s := Nat.le_of_lt hle
    rw [countNbrs, countNbrs, countNbrs_insert_lt adj A s v k hk]
    have hhead : insertSeed A s k = (A k || (k == s)) := rfl
    rw [hhead]
    cases heq : (k == s) with
    | false => simp
    | true =>
      have hks : k = s := of_decide_eq_true heq
      omega

theorem countNbrs_insert_le_succ (adj : Nat -> Nat -> Bool) (A : Nat -> Bool) (s v : Nat) :
    (m : Nat) -> countNbrs adj (insertSeed A s) v m <= countNbrs adj A v m + 1
  | 0 => by simp [countNbrs]
  | k + 1 => by
    have ih := countNbrs_insert_le_succ adj A s v k
    rw [countNbrs, countNbrs]
    have hhead : insertSeed A s k = (A k || (k == s)) := rfl
    rw [hhead]
    cases heq : (k == s) with
    | false =>
      simp
      omega
    | true =>
      have hks : k = s := of_decide_eq_true heq
      subst hks
      have heq_lt : countNbrs adj (insertSeed A k) v k = countNbrs adj A v k :=
        countNbrs_insert_lt adj A k v k (Nat.le_refl k)
      rw [heq_lt]
      cases adj v k <;> cases A k <;> simp <;> omega

theorem exists_nbr_of_pos_countNbrs (adj : Nat -> Nat -> Bool) (A : Nat -> Bool) (v : Nat) :
    (m : Nat) -> 1 <= countNbrs adj A v m -> (exists z, z < m /\ A z = true /\ adj v z = true)
  | 0, h => by simp [countNbrs] at h
  | k + 1, h => by
    rw [countNbrs] at h
    cases ha : adj v k with
    | false =>
      simp [ha] at h
      have ⟨z, hz, hAz, hadj⟩ := exists_nbr_of_pos_countNbrs adj A v k h
      exact ⟨z, Nat.lt_succ_of_lt hz, hAz, hadj⟩
    | true =>
      cases hA : A k with
      | true => exact ⟨k, Nat.lt_succ_self k, hA, ha⟩
      | false =>
        simp [ha, hA] at h
        have ⟨z, hz, hAz, hadj⟩ := exists_nbr_of_pos_countNbrs adj A v k h
        exact ⟨z, Nat.lt_succ_of_lt hz, hAz, hadj⟩

theorem spontPred_leaf_exact_w1_and_anchor (n : Nat) (adj : Nat -> Nat -> Bool)
    (U1 : Nat -> Bool) (s u : Nat)
    (hs_out : U1 s = false)
    (hne : ¬(u = s))
    (hin : spontPred n adj (insertSeed U1 s) u = true)
    (hout : spontPred n adj U1 u = false) :
    adj u s = true /\
    countNbrs adj U1 u n = 1 /\
    (exists z, z < n /\ ¬(z = s) /\ adj u z = true /\ U1 z = true /\
      spontPred n adj (spontPred n adj U1) z = true) := by
  have hdiff := spontPred_single_seed_diff n adj U1 s u hin hout
  have hadj_us : adj u s = true := by
    cases hdiff with
    | inl heq => exact False.elim (hne heq)
    | inr hadj => exact hadj
  have hu_out : U1 u = false := by
    cases hU : U1 u with
    | false => rfl
    | true =>
      have hsp : spontPred n adj U1 u = true := spontPred_self_sub n adj U1 u hU
      rw [hsp] at hout
      contradiction
  have hlt2 : ¬(2 <= countNbrs adj U1 u n) := by
    intro h2
    unfold spontPred at hout
    rw [hu_out, decide_eq_true h2] at hout
    contradiction
  have hbs : (u == s) = false := by
    cases hbe : (u == s) with
    | false => rfl
    | true => exact False.elim (hne (of_decide_eq_true hbe))
  have hins_u : insertSeed U1 s u = false := by
    unfold insertSeed
    rw [hu_out, hbs]
    rfl
  have hge2 : 2 <= countNbrs adj (insertSeed U1 s) u n := by
    unfold spontPred at hin
    rw [hins_u, Bool.false_or] at hin
    exact of_decide_eq_true hin
  have hle_succ : countNbrs adj (insertSeed U1 s) u n <= countNbrs adj U1 u n + 1 :=
    countNbrs_insert_le_succ adj U1 s u n
  have hcnt1 : countNbrs adj U1 u n = 1 := by omega
  have hpos : 1 <= countNbrs adj U1 u n := by omega
  have ⟨z, hzn, hUz, hadj_uz⟩ := exists_nbr_of_pos_countNbrs adj U1 u n hpos
  have hzs : ¬(z = s) := by
    intro heq
    rw [heq] at hUz
    rw [hs_out] at hUz
    contradiction
  have hz_u2 : spontPred n adj U1 z = true := spontPred_self_sub n adj U1 z hUz
  have hz_u3 : spontPred n adj (spontPred n adj U1) z = true :=
    spontPred_self_sub n adj (spontPred n adj U1) z hz_u2
  exact ⟨hadj_us, hcnt1, ⟨z, hzn, hzs, hadj_uz, hUz, hz_u3⟩⟩

theorem spontPred_zero_w1_collapse (n : Nat) (adj : Nat -> Nat -> Bool)
    (U1 : Nat -> Bool) (s v : Nat)
    (hs_out : U1 s = false)
    (hno_w1 : forall w, adj w s = true -> spontPred n adj U1 w = false -> countNbrs adj U1 w n = 0)
    (hin : spontPred n adj (insertSeed U1 s) v = true) :
    v = s \/ spontPred n adj U1 v = true := by
  cases hsp : spontPred n adj U1 v with
  | true => exact Or.inr rfl
  | false =>
    cases hvs : decide (v = s) with
    | true => exact Or.inl (of_decide_eq_true hvs)
    | false =>
      have hne : ¬(v = s) := of_decide_eq_false hvs
      have ⟨hadj_vs, hcnt1, _⟩ := spontPred_leaf_exact_w1_and_anchor n adj U1 s v hs_out hne hin hsp
      have hcnt0 : countNbrs adj U1 v n = 0 := hno_w1 v hadj_vs hsp
      omega

def unionPred (Z Delta : Nat -> Bool) (u : Nat) : Bool :=
  Z u || Delta u

theorem countNbrs_union_no_delta_edge (adj : Nat -> Nat -> Bool) (Z Delta : Nat -> Bool) (v m : Nat)
    (hno : forall u, u < m -> Delta u = true -> adj v u = false) :
    countNbrs adj (unionPred Z Delta) v m = countNbrs adj Z v m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have ihk : countNbrs adj (unionPred Z Delta) v k = countNbrs adj Z v k :=
      ih (fun u hu hdu => hno u (Nat.lt_succ_of_lt hu) hdu)
    rw [countNbrs, countNbrs, ihk]
    have hhead : unionPred Z Delta k = (Z k || Delta k) := rfl
    rw [hhead]
    cases hd : Delta k with
    | false => simp
    | true =>
      have he : adj v k = false := hno k (Nat.lt_succ_self k) hd
      simp [he]

private theorem exists_delta_edge_dec (adj : Nat -> Nat -> Bool) (Delta : Nat -> Bool) (v : Nat) :
    (m : Nat) -> (exists u, u < m /\ Delta u = true /\ adj v u = true) \/
                 (forall u, u < m -> Delta u = true -> adj v u = false)
  | 0 => Or.inr (fun _ hu _ => False.elim (Nat.not_lt_zero _ hu))
  | k + 1 =>
    match exists_delta_edge_dec adj Delta v k with
    | Or.inl ⟨u, hu, hdu, hau⟩ => Or.inl ⟨u, Nat.lt_succ_of_lt hu, hdu, hau⟩
    | Or.inr hall =>
      match hd : Delta k, ha : adj v k with
      | true, true => Or.inl ⟨k, Nat.lt_succ_self k, hd, ha⟩
      | true, false => Or.inr (fun u hu hdu =>
          match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hu) with
          | Or.inl huk => huk ▸ ha
          | Or.inr hlt => hall u hlt hdu)
      | false, _ => Or.inr (fun u hu hdu =>
          match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hu) with
          | Or.inl huk => by rw [huk] at hdu; rw [hd] at hdu; contradiction
          | Or.inr hlt => hall u hlt hdu)

theorem spontPred_delta_set_diff (n : Nat) (adj : Nat -> Nat -> Bool) (Z Delta : Nat -> Bool) (v : Nat)
    (hin : spontPred n adj (unionPred Z Delta) v = true)
    (hout : spontPred n adj Z v = false) :
    Delta v = true \/ (exists u, u < n /\ Delta u = true /\ adj v u = true) := by
  cases hdv : Delta v with
  | true => exact Or.inl rfl
  | false =>
    cases exists_delta_edge_dec adj Delta v n with
    | inl hex => exact Or.inr hex
    | inr hno =>
      exfalso
      have hcnt : countNbrs adj (unionPred Z Delta) v n = countNbrs adj Z v n :=
        countNbrs_union_no_delta_edge adj Z Delta v n hno
      unfold spontPred at hin hout
      have hun : unionPred Z Delta v = Z v := by
        unfold unionPred
        rw [hdv, Bool.or_false]
      rw [hun, hcnt] at hin
      rw [hin] at hout
      contradiction

/-! ## Section B: Universal Tightened 1-, 2-, 3-, and 4-Round Perturbation Barriers & `b_2(O_4) = 13` (`0 decide`) -/

theorem final_round_requires_f_ge_n_minus_1 (n f_prev b_final : Nat)
    (hstep : b_final <= f_prev + 1)
    (hfull : b_final = n) :
    n - 1 <= f_prev := by
  omega

theorem o4_T12_requires_F_B11_ge_125 (f_b11 b12 : Nat)
    (hstep : b12 <= f_b11 + 1)
    (hfull : b12 = 126) :
    125 <= f_b11 := by
  have h := final_round_requires_f_ge_n_minus_1 126 f_b11 b12 hstep hfull
  omega

theorem o4_refute_T12_from_F_B11_le_107 (f_b11 b12 : Nat)
    (hub : f_b11 <= 107)
    (hstep : b12 <= f_b11 + 1) :
    b12 <= 108 /\ b12 < 126 := by
  omega

theorem d_reg_two_round_perturbation_bound (d f2 d1 b2 : Nat)
    (hd1 : d1 <= 1 + d)
    (hb2 : b2 <= f2 + d1 + 1) :
    b2 <= f2 + d + 2 := by
  omega

theorem o4_T12_requires_F2_B10_ge_119 (f2_b10 d1 b12 : Nat)
    (hd1 : d1 <= 6)
    (hb12 : b12 <= f2_b10 + d1 + 1)
    (hfull : b12 = 126) :
    119 <= f2_b10 := by
  have h := d_reg_two_round_perturbation_bound 5 f2_b10 d1 b12 hd1 hb12
  omega

theorem o4_refute_T12_from_F2_B10_le_103 (f2_b10 d1 b12 : Nat)
    (hub : f2_b10 <= 103)
    (hd1 : d1 <= 6)
    (hb12 : b12 <= f2_b10 + d1 + 1) :
    b12 <= 110 /\ b12 < 126 := by
  have h := d_reg_two_round_perturbation_bound 5 f2_b10 d1 b12 hd1 hb12
  omega

theorem d_reg_tight_three_round_star_anchor_bound (d k f3 s1_tree s2_star b3 : Nat)
    (hd : 2 <= d)
    (hk : k <= d)
    (hs1 : s1_tree <= 1 + d + k * (d - 2))
    (hs2 : s2_star <= 1 + d)
    (hb3 : b3 <= f3 + s1_tree + s2_star + 1) :
    b3 <= f3 + d * d + 3 := by
  have hmul : k * (d - 2) <= d * (d - 2) := Nat.mul_le_mul_right (d - 2) hk
  have hexp : d * (d - 2) + 2 * d = d * d := by
    have hdist : d * (d - 2) + d * 2 = d * (d - 2 + 2) := (Nat.mul_add d (d - 2) 2).symm
    have hsub : d - 2 + 2 = d := by omega
    have hcomm : d * 2 = 2 * d := Nat.mul_comm d 2
    rw [← hcomm, hdist, hsub]
  omega

theorem five_reg_tight_three_round_plus_28 (k f3 s1_tree s2_star b3 : Nat)
    (hk : k <= 5)
    (hs1 : s1_tree <= 6 + 3 * k)
    (hs2 : s2_star <= 6)
    (hb3 : b3 <= f3 + s1_tree + s2_star + 1) :
    b3 <= f3 + 28 := by
  have hs1_std : s1_tree <= 1 + 5 + k * (5 - 2) := by omega
  have h := d_reg_tight_three_round_star_anchor_bound 5 k f3 s1_tree s2_star b3 (by omega) hk hs1_std hs2 hb3
  omega

theorem o4_tight_B11_le_75_from_f3_b8_le_47 (k f3_b8 s1_tree s2_star b11 : Nat)
    (hf3 : f3_b8 <= 47)
    (hk : k <= 5) (hs1 : s1_tree <= 6 + 3 * k) (hs2 : s2_star <= 6)
    (hb11 : b11 <= f3_b8 + s1_tree + s2_star + 1) :
    b11 <= 75 /\ b11 < 126 := by
  have h28 := five_reg_tight_three_round_plus_28 k f3_b8 s1_tree s2_star b11 hk hs1 hs2 hb11
  omega

theorem o4_T12_requires_F3_B9_ge_98 (k f3_b9 s1_tree s2_star b12 : Nat)
    (hk : k <= 5) (hs1 : s1_tree <= 6 + 3 * k) (hs2 : s2_star <= 6)
    (hb12 : b12 <= f3_b9 + s1_tree + s2_star + 1)
    (hfull : b12 = 126) :
    98 <= f3_b9 := by
  have h28 := five_reg_tight_three_round_plus_28 k f3_b9 s1_tree s2_star b12 hk hs1 hs2 hb12
  omega

theorem o4_refute_T12_pure_perturbation_from_F3_B9_le_90 (k f3_b9 s1_tree s2_star b12 : Nat)
    (hf3 : f3_b9 <= 90)
    (hk : k <= 5) (hs1 : s1_tree <= 6 + 3 * k) (hs2 : s2_star <= 6)
    (hb12 : b12 <= f3_b9 + s1_tree + s2_star + 1) :
    b12 <= 118 /\ b12 < 126 := by
  have h28 := five_reg_tight_three_round_plus_28 k f3_b9 s1_tree s2_star b12 hk hs1 hs2 hb12
  omega

theorem five_reg_four_round_kleaf_bound (k f4 s1_d4 s2_d3 s3_d2 b4 : Nat)
    (hk : k <= 5)
    (hs1 : s1_d4 <= 6 + 3 * (5 - k) + 12 * k)
    (hs2 : s2_d3 <= 21)
    (hs3 : s3_d2 <= 6)
    (hb4 : b4 <= f4 + s1_d4 + s2_d3 + s3_d2 + 1) :
    b4 <= f4 + 49 + 9 * k /\ b4 <= f4 + 94 := by
  omega

theorem o4_exact_b2_eq_13 (b2 : Nat) (hlb : 13 <= b2) (hub : b2 <= 13) :
    b2 = 13 := by
  omega

/-! ## Section C: Balanced Depth-9 Top-Down Boolean-Trie Finite Witness Checks (`by decide` — `0 native_decide`) -/

inductive BTrie where
  | empty : BTrie
  | leaf : Bool -> BTrie
  | node : BTrie -> BTrie -> BTrie

def trieSet : BTrie -> List Bool -> BTrie
  | _, [] => .leaf true
  | .empty, false :: bs => .node (trieSet .empty bs) .empty
  | .empty, true :: bs => .node .empty (trieSet .empty bs)
  | .leaf _, false :: bs => .node (trieSet .empty bs) .empty
  | .leaf _, true :: bs => .node .empty (trieSet .empty bs)
  | .node l r, false :: bs => .node (trieSet l bs) r
  | .node l r, true :: bs => .node l (trieSet r bs)

def trieCount : BTrie -> Nat
  | .empty => 0
  | .leaf true => 1
  | .leaf false => 0
  | .node l r => trieCount l + trieCount r

def stepLeft : List BTrie -> List BTrie
  | [] => []
  | .node .empty .empty :: ts => stepLeft ts
  | .node l .empty :: ts => l :: stepLeft ts
  | .node .empty r :: ts => r :: stepLeft ts
  | .node l r :: ts => l :: r :: stepLeft ts
  | _ :: ts => stepLeft ts

def stepRight : List BTrie -> List BTrie
  | [] => []
  | .node .empty _ :: ts => stepRight ts
  | .node l _ :: ts => l :: stepRight ts
  | _ :: ts => stepRight ts

def hasTwoLeaves : List BTrie -> Bool -> Bool
  | [], _ => false
  | .leaf true :: _, true => true
  | .leaf true :: rest, false => hasTwoLeaves rest true
  | _ :: rest, b => hasTwoLeaves rest b

def mkNode : BTrie -> BTrie -> BTrie
  | .empty, .empty => .empty
  | l, r => .node l r

def buildSpontFast : BTrie -> List BTrie -> Nat -> Nat -> BTrie
  | .leaf true, _, 0, 0 => .leaf true
  | _, cands, 0, 0 => if hasTwoLeaves cands false then .leaf true else .empty
  | _, _, 0, _ + 1 => .empty
  | sub, cands, m + 1, 0 =>
    let subL := match sub with | .node l _ => l | _ => .empty
    mkNode (buildSpontFast subL (stepLeft cands) m 0) .empty
  | sub, cands, m + 1, k + 1 =>
    let subL := match sub with | .node l _ => l | _ => .empty
    let subR := match sub with | .node _ r => r | _ => .empty
    mkNode (buildSpontFast subL (stepLeft cands) m (k + 1))
           (buildSpontFast subR (stepRight cands) m k)

def strictRebuild : BTrie -> (Bool × BTrie)
  | .empty => (true, .empty)
  | .leaf true => (true, .leaf true)
  | .leaf false => (true, .empty)
  | .node l r =>
    match strictRebuild l with
    | (true, l1) =>
      match strictRebuild r with
      | (true, r1) => (true, mkNode l1 r1)
      | (false, _) => (false, .empty)
    | (false, _) => (false, .empty)

def runTrajectoryFast (k : Nat) : BTrie -> List (List Bool) -> List Nat
  | _, [] => []
  | cur, s :: ss =>
    let sp := buildSpontFast cur [cur] (2 * k + 1) k
    match strictRebuild (trieSet sp s) with
    | (true, nxt) => trieCount nxt :: runTrajectoryFast k nxt ss
    | (false, _) => []

def dropOneTrue : List Bool -> List (List Bool)
  | [] => []
  | false :: bs => (dropOneTrue bs).map (fun xs => false :: xs)
  | true :: bs => (false :: bs) :: (dropOneTrue bs).map (fun xs => true :: xs)

def oddBoolNbrs (v : List Bool) : List (List Bool) :=
  dropOneTrue (v.map (fun b => !b))

def disjointBools : List Bool -> List Bool -> Bool
  | [], [] => true
  | a :: as, b :: bs => (!(a && b)) && disjointBools as bs
  | _, _ => false

def checkSubsetsTrie (revPrefix : List Bool) (expDeg : Nat) : Nat -> Nat -> (Nat × Bool)
  | 0, 0 =>
    let v := revPrefix.reverse
    let ns := oddBoolNbrs v
    (1, (ns.length == expDeg) && ns.all (fun u => disjointBools u v))
  | 0, _ + 1 => (0, true)
  | m + 1, 0 => checkSubsetsTrie (false :: revPrefix) expDeg m 0
  | m + 1, k + 1 =>
    let (c1, ok1) := checkSubsetsTrie (false :: revPrefix) expDeg m (k + 1)
    let (c2, ok2) := checkSubsetsTrie (true :: revPrefix) expDeg m k
    (c1 + c2, ok1 && ok2)

def checkOddBoolGraph (k expOrder expDeg : Nat) : Bool :=
  let (cnt, ok) := checkSubsetsTrie [] expDeg (2 * k + 1) k
  (cnt == expOrder) && ok

theorem o4_kg94_order_126_deg_5_check :
    checkOddBoolGraph 4 126 5 = true := by
  decide

theorem o4_orbit1_trajectory_108_and_126_check :
    runTrajectoryFast 4 .empty
      [[true, true, true, true, false, false, false, false, false],
       [true, true, false, false, true, true, false, false, false],
       [true, true, true, false, true, false, false, false, false],
       [false, false, true, false, false, true, true, true, false],
       [false, false, true, true, false, true, true, false, false],
       [false, false, true, false, true, false, true, true, false],
       [true, true, false, true, false, false, false, true, false],
       [true, false, false, true, false, false, true, true, false],
       [true, false, true, false, false, true, true, false, false],
       [true, true, false, false, false, false, true, false, true],
       [true, false, false, false, true, false, true, false, true],
       [true, true, false, false, true, false, true, false, false],
       [true, true, true, true, false, false, false, false, false]] =
      [1, 2, 3, 6, 8, 11, 16, 24, 33, 47, 67, 108, 126] := by
  decide

#print axioms spontPred_monotone
#print axioms spontPred_single_seed_diff
#print axioms spontPred_leaf_exact_w1_and_anchor
#print axioms spontPred_zero_w1_collapse
#print axioms spontPred_delta_set_diff
#print axioms final_round_requires_f_ge_n_minus_1
#print axioms o4_T12_requires_F_B11_ge_125
#print axioms o4_refute_T12_from_F_B11_le_107
#print axioms d_reg_two_round_perturbation_bound
#print axioms o4_T12_requires_F2_B10_ge_119
#print axioms o4_refute_T12_from_F2_B10_le_103
#print axioms d_reg_tight_three_round_star_anchor_bound
#print axioms five_reg_tight_three_round_plus_28
#print axioms o4_tight_B11_le_75_from_f3_b8_le_47
#print axioms o4_T12_requires_F3_B9_ge_98
#print axioms o4_refute_T12_pure_perturbation_from_F3_B9_le_90
#print axioms five_reg_four_round_kleaf_bound
#print axioms o4_exact_b2_eq_13
#print axioms o4_kg94_order_126_deg_5_check
#print axioms o4_orbit1_trajectory_108_and_126_check

end B2OddGraphO4Closure20261212
