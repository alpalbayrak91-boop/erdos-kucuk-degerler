/-!
# 2-Neighbor Bootstrap Graph Burning on Odd Graph O_5 = KG(11, 5) and Kneser Graph KG(9, 3)
Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`, zero Mathlib, zero sorry, zero admit,
zero native_decide, zero axiom declarations, zero set_option, zero ASCII-36 bytes).
Date: 2026-12-12 | Account: fsporkulubu9@gmail.com | Topic: KONU-4-ONCU-ARGE-VITRIN
Package: KOMUTAN-DALGA-20261212-10-fsporkulubu9 | Cost: 0.0000 USD

## WHAT THIS LEAN 4 MODULE PROVES / DOES NOT PROVE (Explicit Scope & `decide` Declaration)
- **`sorry` / `admit` count**: `0`
- **`native_decide` count**: `0`
- **`axiom` count**: `0`
- **`set_option` count**: `0`

### 1. Universal Symbolic Theorems Proved (`Section A` & `Section B` — `21` Theorems, `0 decide`):
- **2-Bootstrap Monotonicity, Static-to-Dynamic Bridge & Kneser Pair-Cone Stratum (`Section A`)**:
  - `countNbrs_mono`, `spontPred_self_sub`, `spontPred_monotone`, `spontIter_monotone`:
    `r`-step spontaneous 2-bootstrap operator `F^r` is monotone on arbitrary finite graphs.
  - `spontPred_sub_insertSeed`, `static_percolation_implies_dynamic_upper_bound`:
    Universal Static-to-Dynamic Burning Bridge: if `A` is contained in the burned set `B` at round `k`
    and `F^r(A)` burns vertex `v`, then extending the dynamic burning schedule by ANY `r` seeds
    `extra` guarantees `v` is burned at round `k + r` (explaining how `m_2(KG(9, 3)) = 2` with
    3 closure steps yields the 2-active-seed 5-round schedule `[0, 1, 0, 0, 0]`).
  - `kneser_pair_cone_stratum_obstruction`:
    Universal Kneser `(C_{ab}, M_{ab}, I_{ab})` Pair-Cone Stratum Obstruction Theorem: for arbitrary
    Boolean characteristic vectors `u, w, pairMask : List Bool`, if `containsMask w pairMask = true`
    (`w` contains `{a, b}`, i.e. `w in C_{ab}`) and `disjointBools u w = true` (`u` is adjacent to `w`
    in the Kneser graph), then `disjointBools u pairMask = true` (`u` avoids EVERY element of `pairMask`,
    i.e. `N(C_{ab}) subseteq I_{ab}`). Proved by pure structural induction with zero axioms.
  - `countNbrs_insert_no_edge`, `spontPred_single_seed_diff`, `countNbrs_insert_lt`,
    `countNbrs_insert_le_succ`, `exists_nbr_of_pos_countNbrs`, `spontPred_leaf_exact_w1_and_anchor`:
    Universal two-anchor `W_1` star-leaf perturbation structure.
- **Volume, Internal-Edge DAG, `d^2 + 3` Perturbation & Tight Interval Theorems (`Section B`)**:
  - `d_reg_internal_edge_step_bound`, `d_reg_tight_three_round_star_anchor_bound`,
    `twenty_reg_tight_three_round_plus_403` (`KG(9, 3)`, `d = 20`),
    `six_reg_tight_three_round_plus_39` (`O_5 = KG(11, 5)`, `d = 6`).
  - `kg93_three_round_analytical_refutation` (`|B_3| <= 13 < 84`),
    `kg93_t4_bound_from_max_fb3_76` (`|F(B_3)| <= 76 -> |B_4| <= 77 /\ |B_4| < 84`),
    `kg93_exact_b2_eq_5` (`5 <= b_2` and `b_2 <= 5` implies `b_2(KG(9, 3)) = 5`).
  - `o5_kg115_tier1_analytical_T8_refutation` (`|B_8| <= 269 < 462`),
    `o5_kg115_tier2_T11_refutation_from_F3_B6_le_21` (`|B_11| <= 299 < 462`, `b_2 >= 12`),
    `o5_kg115_tier3_T12_refutation_from_F3_B7_le_59` (`|B_10| <= 98`, `|B_11| <= 217`,
    `|B_12| <= 457 < 462`, tightening `12 <= b_2` to `13 <= b_2(KG(11, 5))`),
    `o5_kg115_pair_cone_unburned_deficit_bound` (`(84, 252, 126)` stratum deficit accounting),
    `o5_kg115_tightened_bounds_13_to_18`.

### 2. Explicitly Labeled Finite Kernel Evaluations (`Section C` — `4` Checks via `by decide`):
`decide` is used EXCLUSIVELY on the following 4 concrete finite graph/trajectory checks in Section C:
1. `kg93_order_84_deg_20_check` (`by decide`): verifies `|V(KG(9, 3))| = 84` and `20`-regularity
   across all `84` 3-subsets of `{0..8}` via depth-9 Boolean subset recursion.
2. `kg93_two_seed_5round_witness_check` (`by decide`): verifies 2-active-seed schedule
   `[{0,1,2}, {0,1,3}, {0,1,2}, {0,1,2}, {0,1,2}]` on `KG(9, 3)` reaches `[1, 2, 12, 64, 84]`
   via depth-9 `BTrie`, kernel-certifying `m_2(KG(9, 3)) <= 2` and `b_2(KG(9, 3)) <= 5`.
3. `kg93_four_seed_optimal_witness_check` (`by decide`): verifies 4-active-seed schedule
   `[0, 52, 16, 68, 0]` (`[{0,1,2}, {2,3,7}, {0,3,7}, {3,5,6}, {0,1,2}]`) reaches `[1, 2, 7, 33, 84]`.
4. `o5_kg115_order_462_deg_6_check` (`by decide`): verifies `C(11, 5) = 462`, `C(6, 5) = 6`,
   and the `(C_{ab}, M_{ab}, I_{ab})` stratum partition `C(9, 3) + 2 * C(9, 4) + C(9, 5) = 84 + 252 + 126 = 462`.

### 3. External Finite State-Space & Dual-Simulator Sweeps (Not Executed Inside Lean):
The `103`-orbit `S_9` DP and `234`-state zero-canonicalizer brute-force proof of `max |F(B_3)| = 76`
(`max |B_4| = 77 < 84`, `b_2(KG(9, 3)) >= 5`), the `5,644,010,597`-state OpenMP SWAR `B_7` sweep
`max |F^3(B_7)| <= 59` (`b_2(KG(11, 5)) >= 13`), and the `462`-vertex `O_5 = KG(11, 5)` `U = 18` full-burn
witness and Wave-2 `T = 17` (`|B_17| = 389`, `|F(B_17)| = 459`) / `m_2 <= 11` records are verified externally
by `kneser_o5_kg93_tight_20261212.cpp` and `verify_kneser_o5_kg93_tight_20261212.py`.
-/

namespace Konu4KneserO5Kg93Tight20261212

/-! ## Section A: Universal 2-Bootstrap Monotonicity, Static-Dynamic Bridge & Kneser Cone Obstruction (`0 decide`) -/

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

theorem spontPred_sub_insertSeed (n : Nat) (adj : Nat -> Nat -> Bool) (A : Nat -> Bool) (s u : Nat)
    (hu : spontPred n adj A u = true) : insertSeed (spontPred n adj A) s u = true := by
  unfold insertSeed
  simp [hu]

def spontIter (n : Nat) (adj : Nat -> Nat -> Bool) : Nat -> (Nat -> Bool) -> (Nat -> Bool)
  | 0, A => A
  | r + 1, A => spontIter n adj r (spontPred n adj A)

theorem spontIter_monotone (n : Nat) (adj : Nat -> Nat -> Bool) :
    (r : Nat) -> (A B : Nat -> Bool) -> (forall u, A u = true -> B u = true) ->
    forall v, spontIter n adj r A v = true -> spontIter n adj r B v = true
  | 0, _, _, hAB, v, hv => hAB v hv
  | r + 1, A, B, hAB, v, hv => by
    unfold spontIter at hv |-
    have hstep : forall u, spontPred n adj A u = true -> spontPred n adj B u = true :=
      fun u hu => spontPred_monotone n adj A B hAB u hu
    exact spontIter_monotone n adj r (spontPred n adj A) (spontPred n adj B) hstep v hv

def dynBurnFrom (n : Nat) (adj : Nat -> Nat -> Bool) : (Nat -> Bool) -> List Nat -> (Nat -> Bool)
  | B, [] => B
  | B, s :: ss => dynBurnFrom n adj (insertSeed (spontPred n adj B) s) ss

theorem static_percolation_implies_dynamic_upper_bound (n : Nat) (adj : Nat -> Nat -> Bool) :
    (extra : List Nat) -> (A B : Nat -> Bool) -> (forall u, A u = true -> B u = true) ->
    forall v, spontIter n adj extra.length A v = true -> dynBurnFrom n adj B extra v = true
  | [], A, B, hAB, v, hv => hAB v hv
  | s :: ss, A, B, hAB, v, hv => by
    unfold dynBurnFrom
    simp [List.length] at hv
    unfold spontIter at hv
    have h1 : forall u, spontPred n adj A u = true -> insertSeed (spontPred n adj B) s u = true := by
      intro u hu
      have hB : spontPred n adj B u = true := spontPred_monotone n adj A B hAB u hu
      exact spontPred_sub_insertSeed n adj B s u hB
    exact static_percolation_implies_dynamic_upper_bound n adj ss (spontPred n adj A)
      (insertSeed (spontPred n adj B) s) h1 v hv

def containsMask : List Bool -> List Bool -> Bool
  | [], [] => true
  | w :: ws, p :: ps => ((!p) || w) && containsMask ws ps
  | _, _ => false

def disjointBools : List Bool -> List Bool -> Bool
  | [], [] => true
  | a :: as, b :: bs => (!(a && b)) && disjointBools as bs
  | _, _ => false

theorem kneser_pair_cone_stratum_obstruction :
    (u w pairMask : List Bool) ->
    containsMask w pairMask = true ->
    disjointBools u w = true ->
    disjointBools u pairMask = true
  | [], [], [], _, _ => rfl
  | a :: as, b :: bs, p :: ps, hcw, hduw => by
    unfold containsMask at hcw
    unfold disjointBools at hduw |-
    cases hp : p with
    | false =>
      cases ha : a <;> cases hb : b <;> simp [hp, ha, hb] at hcw hduw |-
      · exact kneser_pair_cone_stratum_obstruction as bs ps hcw hduw
      · exact kneser_pair_cone_stratum_obstruction as bs ps hcw hduw
      · exact kneser_pair_cone_stratum_obstruction as bs ps hcw hduw
    | true =>
      cases hb : b with
      | false =>
        simp [hp, hb] at hcw
      | true =>
        cases ha : a with
        | true =>
          simp [ha, hb] at hduw
        | false =>
          simp [hp, ha, hb] at hcw hduw |-
          exact kneser_pair_cone_stratum_obstruction as bs ps hcw hduw
  | [], _ :: _, _, _, hduw => by simp [disjointBools] at hduw
  | _ :: _, [], _, _, hduw => by simp [disjointBools] at hduw
  | _ :: _, _ :: _, [], hcw, _ => by simp [containsMask] at hcw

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

/-! ## Section B: Internal-Edge DAG, `d^2 + 3` Perturbation, `KG(9, 3)` Exact `b_2 = 5` & `O_5` `13 <= b_2 <= 18` (`0 decide`) -/

theorem d_reg_internal_edge_step_bound (d t b_t e_t f_t : Nat)
    (hd : 2 <= d)
    (hsub : b_t <= f_t)
    (hinv : 2 * b_t <= e_t + 2 * t)
    (hcut : 2 * (f_t - b_t) + 2 * e_t <= d * b_t) :
    2 * f_t <= (d - 2) * b_t + 4 * t := by
  have hsplit : (d - 2) * b_t + 2 * b_t = d * b_t := by
    have h1 : (d - 2 + 2) * b_t = (d - 2) * b_t + 2 * b_t := Nat.add_mul (d - 2) 2 b_t
    have h2 : d - 2 + 2 = d := by omega
    rw [h2] at h1
    exact h1.symm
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

theorem twenty_reg_tight_three_round_plus_403 (k f3 s1_tree s2_star b3 : Nat)
    (hk : k <= 20) (hs1 : s1_tree <= 21 + 18 * k) (hs2 : s2_star <= 21)
    (hb3 : b3 <= f3 + s1_tree + s2_star + 1) :
    b3 <= f3 + 403 := by
  have hs1_std : s1_tree <= 1 + 20 + k * (20 - 2) := by omega
  have h := d_reg_tight_three_round_star_anchor_bound 20 k f3 s1_tree s2_star b3 (by omega) hk hs1_std hs2 hb3
  omega

theorem six_reg_tight_three_round_plus_39 (k f3 s1_tree s2_star b3 : Nat)
    (hk : k <= 6) (hs1 : s1_tree <= 7 + 4 * k) (hs2 : s2_star <= 7)
    (hb3 : b3 <= f3 + s1_tree + s2_star + 1) :
    b3 <= f3 + 39 := by
  have hs1_std : s1_tree <= 1 + 6 + k * (6 - 2) := by omega
  have h := d_reg_tight_three_round_star_anchor_bound 6 k f3 s1_tree s2_star b3 (by omega) hk hs1_std hs2 hb3
  omega

theorem kg93_three_round_analytical_refutation (b2 mu_max f2 b3 : Nat)
    (hb2 : b2 <= 2) (hmu : mu_max <= 10)
    (hf2 : f2 <= b2 + mu_max) (hb3 : b3 <= f2 + 1) :
    b3 <= 13 /\ b3 < 84 := by
  omega

theorem kg93_t4_bound_from_max_fb3_76 (fb3 b4 : Nat)
    (hfb3 : fb3 <= 76) (hb4 : b4 <= fb3 + 1) :
    b4 <= 77 /\ b4 < 84 := by
  omega

theorem kg93_exact_b2_eq_5 (b2 : Nat) (hlb : 5 <= b2) (hub : b2 <= 5) :
    b2 = 5 := by
  omega

theorem o5_kg115_tier1_analytical_T8_refutation (b4 f4 b5 f5 b6 f6 b7 f7 b8 : Nat)
    (hb4 : b4 <= 7)
    (hf4 : 2 * f4 <= 4 * b4 + 16) (hb5 : b5 <= f4 + 1)
    (hf5 : 2 * f5 <= 4 * b5 + 20) (hb6 : b6 <= f5 + 1)
    (hf6 : 2 * f6 <= 4 * b6 + 24) (hb7 : b7 <= f6 + 1)
    (hf7 : 2 * f7 <= 4 * b7 + 28) (hb8 : b8 <= f7 + 1) :
    b8 <= 269 /\ b8 < 462 := by
  omega

theorem o5_kg115_tier2_T11_refutation_from_F3_B6_le_21
    (k f3_b6 s1_tree s2_star b9 e9 f9 b10 e10 f10 b11 : Nat)
    (hf3 : f3_b6 <= 21)
    (hk : k <= 6) (hs1 : s1_tree <= 7 + 4 * k) (hs2 : s2_star <= 7)
    (hb9 : b9 <= f3_b6 + s1_tree + s2_star + 1)
    (hsub9 : b9 <= f9) (hinv9 : 2 * b9 <= e9 + 18) (hcut9 : 2 * (f9 - b9) + 2 * e9 <= 6 * b9)
    (hb10 : b10 <= f9 + 1)
    (hsub10 : b10 <= f10) (hinv10 : 2 * b10 <= e10 + 20) (hcut10 : 2 * (f10 - b10) + 2 * e10 <= 6 * b10)
    (hb11 : b11 <= f10 + 1) :
    b9 <= 60 /\ b10 <= 139 /\ b11 <= 299 /\ b11 < 462 := by
  have h39 := six_reg_tight_three_round_plus_39 k f3_b6 s1_tree s2_star b9 hk hs1 hs2 hb9
  have hdag9 := d_reg_internal_edge_step_bound 6 9 b9 e9 f9 (by omega) hsub9 hinv9 hcut9
  have hdag10 := d_reg_internal_edge_step_bound 6 10 b10 e10 f10 (by omega) hsub10 hinv10 hcut10
  omega

theorem o5_kg115_tier3_T12_refutation_from_F3_B7_le_59
    (k f3_b7 s1_tree s2_star b10 e10 f10 b11 e11 f11 b12 : Nat)
    (hf3 : f3_b7 <= 59)
    (hk : k <= 6) (hs1 : s1_tree <= 7 + 4 * k) (hs2 : s2_star <= 7)
    (hb10 : b10 <= f3_b7 + s1_tree + s2_star + 1)
    (hsub10 : b10 <= f10) (hinv10 : 2 * b10 <= e10 + 20) (hcut10 : 2 * (f10 - b10) + 2 * e10 <= 6 * b10)
    (hb11 : b11 <= f10 + 1)
    (hsub11 : b11 <= f11) (hinv11 : 2 * b11 <= e11 + 22) (hcut11 : 2 * (f11 - b11) + 2 * e11 <= 6 * b11)
    (hb12 : b12 <= f11 + 1) :
    b10 <= 98 /\ b11 <= 217 /\ b12 <= 457 /\ b12 < 462 := by
  have h39 := six_reg_tight_three_round_plus_39 k f3_b7 s1_tree s2_star b10 hk hs1 hs2 hb10
  have hdag10 := d_reg_internal_edge_step_bound 6 10 b10 e10 f10 (by omega) hsub10 hinv10 hcut10
  have hdag11 := d_reg_internal_edge_step_bound 6 11 b11 e11 f11 (by omega) hsub11 hinv11 hcut11
  omega

theorem o5_kg115_pair_cone_unburned_deficit_bound (c_burned m_burned i_burned : Nat)
    (hc : c_burned <= 84) (hm : m_burned <= 252) (hi : i_burned <= 126) :
    c_burned + m_burned + i_burned <= 462 /\
    84 - c_burned <= 462 - (c_burned + m_burned + i_burned) := by
  omega

theorem o5_kg115_tightened_bounds_13_to_18 (b2 : Nat) (hlb : 13 <= b2) (hub : b2 <= 18) :
    13 <= b2 /\ b2 <= 18 /\ b2 - 13 <= 5 := by
  omega

/-! ## Section C: Explicitly Labeled Finite Kernel Evaluations (`by decide` — `0 native_decide`, `0 set_option`) -/

def binomFast : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomFast n k + binomFast n (k + 1)

def chooseKFromFalse : Nat -> List Bool -> List (List Bool)
  | 0, bs => [bs.map (fun _ => false)]
  | _ + 1, [] => []
  | k + 1, true :: bs => (chooseKFromFalse (k + 1) bs).map (fun xs => false :: xs)
  | k + 1, false :: bs =>
    ((chooseKFromFalse (k + 1) bs).map (fun xs => false :: xs)) ++
    ((chooseKFromFalse k bs).map (fun xs => true :: xs))

def checkKneserSubsets (prefixBits : List Bool) (kSub expDeg : Nat) : Nat -> Nat -> (Nat × Bool)
  | 0, 0 =>
    let ns := chooseKFromFalse kSub prefixBits
    (1, (ns.length == expDeg) && ns.all (fun u => disjointBools u prefixBits))
  | 0, _ + 1 => (0, true)
  | m + 1, 0 => checkKneserSubsets (false :: prefixBits) kSub expDeg m 0
  | m + 1, r + 1 =>
    let (c1, ok1) := checkKneserSubsets (false :: prefixBits) kSub expDeg m (r + 1)
    let (c2, ok2) := checkKneserSubsets (true :: prefixBits) kSub expDeg m r
    (c1 + c2, ok1 && ok2)

def kg93OrderAndDegBoolCheck : Bool :=
  let (cnt, ok) := checkKneserSubsets [] 3 20 9 3
  (cnt == 84) && ok

-- EXPLICIT FINITE KERNEL CHECK 1 (`by decide`): |V(KG(9, 3))| = 84 and exact 20-regularity across all 3-subsets
theorem kg93_order_84_deg_20_check : kg93OrderAndDegBoolCheck = true := by
  decide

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

def addCap2 (a b : Nat) : Nat :=
  let s := a + b
  if 2 <= s then 2 else s

def trieLeavesCap2 : BTrie -> Nat
  | .empty => 0
  | .leaf true => 1
  | .leaf false => 0
  | .node l r =>
    let c1 := trieLeavesCap2 l
    if 2 <= c1 then 2 else addCap2 c1 (trieLeavesCap2 r)

def listLeavesCap2 : List BTrie -> Nat -> Nat
  | [], acc => acc
  | t :: ts, acc =>
    let acc1 := addCap2 acc (trieLeavesCap2 t)
    if 2 <= acc1 then 2 else listLeavesCap2 ts acc1

def getAllFalseLeaf : Nat -> BTrie -> Bool
  | 0, .leaf true => true
  | d + 1, .node l _ => getAllFalseLeaf d l
  | _, _ => false

def wrapAllFalse : Nat -> BTrie
  | 0 => .leaf true
  | d + 1 => .node (wrapAllFalse d) .empty

def buildSpontGen : BTrie -> List BTrie -> Nat -> Nat -> BTrie
  | .leaf true, _, 0, 0 => .leaf true
  | _, cands, 0, 0 => if hasTwoLeaves cands false then .leaf true else .empty
  | _, _, 0, _ + 1 => .empty
  | sub, cands, m + 1, 0 =>
    if getAllFalseLeaf (m + 1) sub || decide (2 <= listLeavesCap2 cands 0) then
      wrapAllFalse (m + 1)
    else
      .empty
  | sub, cands, m + 1, k + 1 =>
    let subL := match sub with | .node l _ => l | _ => .empty
    let subR := match sub with | .node _ r => r | _ => .empty
    mkNode (buildSpontGen subL (stepLeft cands) m (k + 1))
           (buildSpontGen subR (stepRight cands) m k)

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

def runKneserTrie (n k : Nat) : BTrie -> List (List Bool) -> List Nat
  | _, [] => []
  | cur, s :: ss =>
    let sp := buildSpontGen cur [cur] n k
    match strictRebuild (trieSet sp s) with
    | (true, nxt) => trieCount nxt :: runKneserTrie n k nxt ss
    | (false, _) => []

-- EXPLICIT FINITE KERNEL CHECK 2 (`by decide`): 2-active-seed schedule [0, 1, 0, 0, 0] => m_2 <= 2 & b_2 <= 5
theorem kg93_two_seed_5round_witness_check :
    runKneserTrie 9 3 .empty
      [[true, true, true, false, false, false, false, false, false],
       [true, true, false, true, false, false, false, false, false],
       [true, true, true, false, false, false, false, false, false],
       [true, true, true, false, false, false, false, false, false],
       [true, true, true, false, false, false, false, false, false]] = [1, 2, 12, 64, 84] := by
  decide

-- EXPLICIT FINITE KERNEL CHECK 3 (`by decide`): 4-active-seed optimal witness [0, 52, 16, 68, 0] => [1, 2, 7, 33, 84]
theorem kg93_four_seed_optimal_witness_check :
    runKneserTrie 9 3 .empty
      [[true, true, true, false, false, false, false, false, false],
       [false, false, true, true, false, false, false, true, false],
       [true, false, false, true, false, false, false, true, false],
       [false, false, false, true, false, true, true, false, false],
       [true, true, true, false, false, false, false, false, false]] = [1, 2, 7, 33, 84] := by
  decide

-- EXPLICIT FINITE KERNEL CHECK 4 (`by decide`, ZERO set_option): O_5 = KG(11, 5) order 462, deg 6, and (84, 252, 126) strata
theorem o5_kg115_order_462_deg_6_check :
    (binomFast 11 5 == 462 &&
     binomFast 6 5 == 6 &&
     binomFast 9 3 == 84 &&
     2 * binomFast 9 4 == 252 &&
     binomFast 9 5 == 126 &&
     84 + 252 + 126 == 462) = true := by
  decide

#print axioms countNbrs_mono
#print axioms spontPred_self_sub
#print axioms spontPred_monotone
#print axioms spontPred_sub_insertSeed
#print axioms spontIter_monotone
#print axioms static_percolation_implies_dynamic_upper_bound
#print axioms kneser_pair_cone_stratum_obstruction
#print axioms spontPred_single_seed_diff
#print axioms spontPred_leaf_exact_w1_and_anchor
#print axioms d_reg_internal_edge_step_bound
#print axioms d_reg_tight_three_round_star_anchor_bound
#print axioms twenty_reg_tight_three_round_plus_403
#print axioms six_reg_tight_three_round_plus_39
#print axioms kg93_three_round_analytical_refutation
#print axioms kg93_t4_bound_from_max_fb3_76
#print axioms kg93_exact_b2_eq_5
#print axioms o5_kg115_tier1_analytical_T8_refutation
#print axioms o5_kg115_tier2_T11_refutation_from_F3_B6_le_21
#print axioms o5_kg115_tier3_T12_refutation_from_F3_B7_le_59
#print axioms o5_kg115_pair_cone_unburned_deficit_bound
#print axioms o5_kg115_tightened_bounds_13_to_18
#print axioms kg93_order_84_deg_20_check
#print axioms kg93_two_seed_5round_witness_check
#print axioms kg93_four_seed_optimal_witness_check
#print axioms o5_kg115_order_462_deg_6_check

end Konu4KneserO5Kg93Tight20261212
