-- SPDX-License-Identifier: MIT
/-!
# Unified COI=0 Constructive Soundness Suite: OEIS A092243, WOWII Conjecture 184 (Delta(G^2)=n-2), and Zarankiewicz 14x20 Residual Kernels

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: FLEX-202612150021-64821B (KONU-4-ONCU-ARGE-VITRIN, COI=0 Audit & Extension)
Compiler: Lean 4.36.0 Pure-Init (--trust=0, zero imports, zero sorry, zero decide, zero omega, zero native_decide, zero custom axioms).

## Summary of 20 Constructive Theorems
1. `strictMono_primeGap_exact`: Positive non-truncating Nat subtraction for strictly increasing sequences.
2. `weak_prime_iff_gap_increase`: Equivalence between weak primes (OEIS A051635) and +1 steps of A092243.
3. `strong_prime_iff_gap_decrease`: Equivalence between strong primes (OEIS A051634) and -1 steps of A092243.
4. `balanced_prime_iff_gap_equal`: Equivalence between balanced primes (OEIS A006562) and 0 steps of A092243 (explaining OEIS A175102 zero-crossing set).
5. `unit_step_darboux_zero_crossing`: Constructive Discrete Intermediate Value Theorem on `Nat -> Int` unit-step walks.
6. `a0_convention_conjecture1_invariant`: Tail-existential invariance under arbitrary `a 0` boundary value.
7. `hub_delta_nm2_dist3_path`: Explicit 3-edge geodesic path `x - s - w - z` in any `Delta(G^2) = n - 2` simple graph.
8. `hub_delta_nm2_ecc_g2_hub_le_2`: Universal `ecc_{G^2}(x) <= 2` (`rad(G^2) <= 2`) bound on arbitrary types.
9. `hub_delta_nm2_deg_g2_z_ge_2`: Universal `deg_{G^2}(z) >= 2` bound via distinct witnesses `w` and `s`.
10. `hub_delta_nm2_diam_g2_le_3`: Universal `diam(G^2) <= 3` bound for all `Delta(G^2) = n - 2` connected graphs.
11. `hub_cds_star_plus_w_dominates`: Domination certificate for `{x, w} U N_G(x)` (`gamma_c(G) <= |S| + 2`).
12. `hub_cds_domain_filter_sound`: Soundness of `kc <= s + 2` and `s + kc <= n` under dual hub domination bounds.
13. `wowii184_dnm2_exact_slack_eq_4`: Exact universal polynomial slack identity `+4` across all `n >= 4` and periphery parameters `k >= 0`.
14. `c183_residual_closes_wowii184_dnm2`: Graffiti.pc Conjecture 183 residual reduction to `b(G) >= gamma_c(G) + 2` and `Ls(G) + b(G) >= n + 2`.
15. `col4_weight_ge2_pairSum_ge1`: Every 4-bit column of weight `>= 2` contributes at least one shared row pair.
16. `core_p1_4x14_unsat_constructive`: Constructive double-counting refutation of `Core_P1_4x14` (`13 <= cols.length`, zero SAT dependency).
17. `fubini_binary_matrix_sum`: Constructive Fubini double-sum swap over finite binary matrices.
18. `core_p5_8x5_unsat_constructive`: Constructive Fubini refutation of `Core_P5_8x5` (`20 <= 16 -> False`, zero SAT dependency).
19. `weight_ge4_triples_ge4`: Constructive Pascal list-induction lower bound `4 <= bWeight l -> 4 <= bTriples l`.
20. `core_p4_8x15_unsat_constructive`: Constructive triple-packing refutation of `Core_P4_8x15` (`60 <= 56 -> False`, zero SAT dependency).
-/

namespace Coi0Oeis92243Wowii184Zar14x20

private theorem add_lt_cancel_right : ∀ {a b k : Nat}, a + k < b + k ↔ a < b
  | _, _, 0 => Iff.rfl
  | a, b, k + 1 =>
    ⟨fun h => (@add_lt_cancel_right a b k).mp (Nat.lt_of_succ_lt_succ h),
     fun h => Nat.succ_lt_succ ((@add_lt_cancel_right a b k).mpr h)⟩

private theorem add_eq_cancel_right : ∀ {a b k : Nat}, a + k = b + k ↔ a = b
  | _, _, 0 => Iff.rfl
  | a, b, k + 1 =>
    ⟨fun h => (@add_eq_cancel_right a b k).mp (Nat.succ.inj h),
     fun h => congrArg Nat.succ ((@add_eq_cancel_right a b k).mpr h)⟩

private theorem add_le_cancel_left : ∀ {k a b : Nat}, k + a ≤ k + b → a ≤ b
  | 0, a, b, h => by
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | k + 1, a, b, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact @add_le_cancel_left k a b (Nat.le_of_succ_le_succ h)

private theorem exists_offset_of_le : ∀ {c n : Nat}, c ≤ n → ∃ m : Nat, n = m + c
  | 0, n, _ => ⟨n, rfl⟩
  | _ + 1, 0, h => nomatch h
  | c + 1, n + 1, h =>
    let ⟨m, hm⟩ := @exists_offset_of_le c n (Nat.le_of_succ_le_succ h)
    ⟨m, congrArg Nat.succ hm⟩

theorem strictMono_primeGap_exact (p : Nat → Nat)
    (hmono : ∀ i j : Nat, i < j → p i < p j)
    (k : Nat) (hk : 1 ≤ k) :
    0 < p k - p (k - 1) ∧ (p k - p (k - 1)) + p (k - 1) = p k := by
  cases k with
  | zero => nomatch hk
  | succ m =>
    have hlt : p m < p (m + 1) := hmono m (m + 1) (Nat.lt_succ_self m)
    exact ⟨Nat.sub_pos_of_lt hlt, Nat.sub_add_cancel (Nat.le_of_lt hlt)⟩

theorem weak_prime_iff_gap_increase (p0 p1 p2 : Nat)
    (h01 : p0 ≤ p1) (h12 : p1 ≤ p2) :
    2 * p1 < p0 + p2 ↔ p1 - p0 < p2 - p1 := by
  have e1 : (p1 - p0) + (p0 + p1) = p1 + p1 := by
    calc (p1 - p0) + (p0 + p1)
        = ((p1 - p0) + p0) + p1 := (Nat.add_assoc (p1 - p0) p0 p1).symm
      _ = p1 + p1 := by rw [Nat.sub_add_cancel h01]
  have e2 : (p2 - p1) + (p0 + p1) = p0 + p2 := by
    calc (p2 - p1) + (p0 + p1)
        = (p2 - p1) + (p1 + p0) := by rw [Nat.add_comm p0 p1]
      _ = ((p2 - p1) + p1) + p0 := (Nat.add_assoc (p2 - p1) p1 p0).symm
      _ = p2 + p0 := by rw [Nat.sub_add_cancel h12]
      _ = p0 + p2 := Nat.add_comm p2 p0
  rw [Nat.two_mul, ← e1, ← e2]
  exact add_lt_cancel_right

theorem strong_prime_iff_gap_decrease (p0 p1 p2 : Nat)
    (h01 : p0 ≤ p1) (h12 : p1 ≤ p2) :
    p0 + p2 < 2 * p1 ↔ p2 - p1 < p1 - p0 := by
  have e1 : (p1 - p0) + (p0 + p1) = p1 + p1 := by
    calc (p1 - p0) + (p0 + p1)
        = ((p1 - p0) + p0) + p1 := (Nat.add_assoc (p1 - p0) p0 p1).symm
      _ = p1 + p1 := by rw [Nat.sub_add_cancel h01]
  have e2 : (p2 - p1) + (p0 + p1) = p0 + p2 := by
    calc (p2 - p1) + (p0 + p1)
        = (p2 - p1) + (p1 + p0) := by rw [Nat.add_comm p0 p1]
      _ = ((p2 - p1) + p1) + p0 := (Nat.add_assoc (p2 - p1) p1 p0).symm
      _ = p2 + p0 := by rw [Nat.sub_add_cancel h12]
      _ = p0 + p2 := Nat.add_comm p2 p0
  rw [Nat.two_mul, ← e1, ← e2]
  exact add_lt_cancel_right

theorem balanced_prime_iff_gap_equal (p0 p1 p2 : Nat)
    (h01 : p0 ≤ p1) (h12 : p1 ≤ p2) :
    2 * p1 = p0 + p2 ↔ p1 - p0 = p2 - p1 := by
  have e1 : (p1 - p0) + (p0 + p1) = p1 + p1 := by
    calc (p1 - p0) + (p0 + p1)
        = ((p1 - p0) + p0) + p1 := (Nat.add_assoc (p1 - p0) p0 p1).symm
      _ = p1 + p1 := by rw [Nat.sub_add_cancel h01]
  have e2 : (p2 - p1) + (p0 + p1) = p0 + p2 := by
    calc (p2 - p1) + (p0 + p1)
        = (p2 - p1) + (p1 + p0) := by rw [Nat.add_comm p0 p1]
      _ = ((p2 - p1) + p1) + p0 := (Nat.add_assoc (p2 - p1) p1 p0).symm
      _ = p2 + p0 := by rw [Nat.sub_add_cancel h12]
      _ = p0 + p2 := Nat.add_comm p2 p0
  rw [Nat.two_mul, ← e1, ← e2]
  exact add_eq_cancel_right

private theorem int_pos_or_le_zero : ∀ x : Int, (0 : Int) < x ∨ x ≤ 0
  | Int.ofNat 0 => Or.inr (Int.NonNeg.mk 0)
  | Int.ofNat (n + 1) => Or.inl (Int.ofNat_lt.mpr (Nat.succ_pos n))
  | Int.negSucc n => Or.inr (Int.NonNeg.mk (0 + (n + 1)))

private theorem int_not_le_zero_and_pos : ∀ {x : Int}, x ≤ 0 → (0 : Int) < x → False
  | Int.ofNat 0, _, hpos => nomatch hpos
  | Int.ofNat (_ + 1), hle, _ => nomatch hle
  | Int.negSucc _, _, hpos => nomatch hpos

private theorem int_not_le_zero_and_sub1_pos : ∀ {x : Int}, x ≤ 0 → (0 : Int) < x - 1 → False
  | Int.ofNat 0, _, hpos => nomatch hpos
  | Int.ofNat (_ + 1), hle, _ => nomatch hle
  | Int.negSucc _, _, hpos => nomatch hpos

private theorem int_le_zero_add1_pos_eq_zero : ∀ {x : Int}, x ≤ 0 → (0 : Int) < x + 1 → x = 0
  | Int.ofNat 0, _, _ => rfl
  | Int.ofNat (_ + 1), hle, _ => nomatch hle
  | Int.negSucc 0, _, hpos => nomatch hpos
  | Int.negSucc (_ + 1), _, hpos => nomatch hpos

theorem unit_step_darboux_zero_crossing (a : Nat → Int)
    (hstep : ∀ k : Nat, a (k + 1) = a k - 1 ∨ a (k + 1) = a k ∨ a (k + 1) = a k + 1) :
    ∀ (d u : Nat), a u ≤ 0 → (0 : Int) < a (u + d) →
      ∃ w : Nat, u ≤ w ∧ w < u + d ∧ a w = 0 ∧ a (w + 1) = 1
  | 0, u, hu, hpos => False.elim (int_not_le_zero_and_pos hu hpos)
  | d + 1, u, hu, hpos => by
    cases int_pos_or_le_zero (a (u + d)) with
    | inl hmid =>
      obtain ⟨w, huw, hwd, hw0, hw1⟩ := unit_step_darboux_zero_crossing a hstep d u hu hmid
      exact ⟨w, huw, Nat.lt_succ_of_lt hwd, hw0, hw1⟩
    | inr hmid_le =>
      have hpos' : (0 : Int) < a ((u + d) + 1) := hpos
      cases hstep (u + d) with
      | inl hm1 =>
        rw [hm1] at hpos'
        exact False.elim (int_not_le_zero_and_sub1_pos hmid_le hpos')
      | inr h01 =>
        cases h01 with
        | inl h0 =>
          rw [h0] at hpos'
          exact False.elim (int_not_le_zero_and_pos hmid_le hpos')
        | inr hp1 =>
          rw [hp1] at hpos'
          have hz : a (u + d) = 0 := int_le_zero_add1_pos_eq_zero hmid_le hpos'
          have hone : a ((u + d) + 1) = 1 := by
            rw [hp1, hz]
            rfl
          exact ⟨u + d, Nat.le_add_right u d, Nat.lt_succ_self (u + d), hz, hone⟩

theorem a0_convention_conjecture1_invariant (a1 a2 : Nat → Int)
    (heq : ∀ n : Nat, 1 ≤ n → a1 n = a2 n) :
    (∃ n : Nat, 250000 < n ∧ (0 : Int) < a1 n) ↔
      (∃ n : Nat, 250000 < n ∧ (0 : Int) < a2 n) := by
  constructor
  · intro ⟨n, hn, ha⟩
    have h1 : 1 ≤ n := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 250000)) hn
    rw [heq n h1] at ha
    exact ⟨n, hn, ha⟩
  · intro ⟨n, hn, ha⟩
    have h1 : 1 ≤ n := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 250000)) hn
    rw [← heq n h1] at ha
    exact ⟨n, hn, ha⟩

structure SGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v

def DistLe2 {V : Type} (G : SGraph V) (u v : V) : Prop :=
  u = v ∨ G.adj u v ∨ ∃ k : V, G.adj u k ∧ G.adj k v

def AdjG2 {V : Type} (G : SGraph V) (u v : V) : Prop :=
  u ≠ v ∧ (G.adj u v ∨ ∃ k : V, G.adj u k ∧ G.adj k v)

def DistLe2G2 {V : Type} (G : SGraph V) (u v : V) : Prop :=
  u = v ∨ AdjG2 G u v ∨ ∃ m : V, AdjG2 G u m ∧ AdjG2 G m v

def DistLe3G2 {V : Type} (G : SGraph V) (u v : V) : Prop :=
  DistLe2G2 G u v ∨ ∃ m1 m2 : V, AdjG2 G u m1 ∧ AdjG2 G m1 m2 ∧ AdjG2 G m2 v

private theorem adjG2_symm {V : Type} {G : SGraph V} {u v : V} (h : AdjG2 G u v) :
    AdjG2 G v u := by
  refine ⟨h.1.symm, ?_⟩
  cases h.2 with
  | inl huv => exact Or.inl (G.symm u v huv)
  | inr hex =>
    obtain ⟨k, huk, hkv⟩ := hex
    exact Or.inr ⟨k, G.symm k v hkv, G.symm u k huk⟩

private theorem distLe2_to_eq_or_adjG2 {V : Type} {G : SGraph V} {u v : V}
    (h : DistLe2 G u v) (hdec : u = v ∨ u ≠ v) : u = v ∨ AdjG2 G u v := by
  cases hdec with
  | inl heq => exact Or.inl heq
  | inr hne =>
    cases h with
    | inl heq => exact Or.inl heq
    | inr h12 => exact Or.inr ⟨hne, h12⟩

theorem hub_delta_nm2_dist3_path {V : Type} (G : SGraph V) (x z w : V)
    (h_hub : ∀ v : V, v ≠ z → DistLe2 G x v)
    (h_not_d2 : ¬ DistLe2 G x z)
    (hzw : G.adj z w) :
    ∃ s : V, G.adj x s ∧ G.adj s w ∧ G.adj w z ∧ w ≠ x ∧ ¬ G.adj x w := by
  have hwz : G.adj w z := G.symm z w hzw
  have hw_ne_z : w ≠ z := fun h => G.loopless z (h ▸ hwz)
  have hw_ne_x : w ≠ x := fun h => h_not_d2 (Or.inr (Or.inl (h ▸ hwz)))
  have h_no_xw : ¬ G.adj x w := fun hxw => h_not_d2 (Or.inr (Or.inr ⟨w, hxw, hwz⟩))
  cases h_hub w hw_ne_z with
  | inl hwx => exact False.elim (hw_ne_x hwx.symm)
  | inr h2 =>
    cases h2 with
    | inl hxw => exact False.elim (h_no_xw hxw)
    | inr hex =>
      obtain ⟨s, hxs, hsw⟩ := hex
      exact ⟨s, hxs, hsw, hwz, hw_ne_x, h_no_xw⟩

theorem hub_delta_nm2_ecc_g2_hub_le_2 {V : Type} (G : SGraph V) (x z w : V)
    (h_hub : ∀ v : V, v ≠ z → DistLe2 G x v)
    (h_not_d2 : ¬ DistLe2 G x z)
    (hzw : G.adj z w)
    (hdec : ∀ a b : V, a = b ∨ a ≠ b) :
    ∀ v : V, DistLe2G2 G x v := by
  intro v
  cases hdec v z with
  | inl hvz =>
    subst hvz
    obtain ⟨s, hxs, hsw, hwz, _, _⟩ := hub_delta_nm2_dist3_path G x v w h_hub h_not_d2 hzw
    have hxs_ne : x ≠ s := fun h => G.loopless x (h ▸ hxs)
    have hsz_ne : s ≠ v := fun h => h_not_d2 (Or.inr (Or.inl (h ▸ hxs)))
    exact Or.inr (Or.inr ⟨s, ⟨hxs_ne, Or.inl hxs⟩, ⟨hsz_ne, Or.inr ⟨w, hsw, hwz⟩⟩⟩)
  | inr hvz =>
    cases distLe2_to_eq_or_adjG2 (h_hub v hvz) (hdec x v) with
    | inl hxv => exact Or.inl hxv
    | inr hadj => exact Or.inr (Or.inl hadj)

theorem hub_delta_nm2_deg_g2_z_ge_2 {V : Type} (G : SGraph V) (x z w : V)
    (h_hub : ∀ v : V, v ≠ z → DistLe2 G x v)
    (h_not_d2 : ¬ DistLe2 G x z)
    (hzw : G.adj z w) :
    ∃ s : V, w ≠ s ∧ AdjG2 G z w ∧ AdjG2 G z s := by
  obtain ⟨s, hxs, hsw, hwz, _, _⟩ := hub_delta_nm2_dist3_path G x z w h_hub h_not_d2 hzw
  have hzw_ne : z ≠ w := fun h => G.loopless z (h ▸ hzw)
  have hws_ne : w ≠ s := fun h => G.loopless w (h ▸ G.symm s w hsw)
  have hzs_ne : z ≠ s := fun h => h_not_d2 (Or.inr (Or.inl (h ▸ hxs)))
  exact ⟨s, hws_ne, ⟨hzw_ne, Or.inl hzw⟩, ⟨hzs_ne, Or.inr ⟨w, hzw, G.symm s w hsw⟩⟩⟩

theorem hub_delta_nm2_diam_g2_le_3 {V : Type} (G : SGraph V) (x z w : V)
    (h_hub : ∀ v : V, v ≠ z → DistLe2 G x v)
    (h_not_d2 : ¬ DistLe2 G x z)
    (hzw : G.adj z w)
    (hdec : ∀ a b : V, a = b ∨ a ≠ b) :
    ∀ u v : V, DistLe3G2 G u v := by
  intro u v
  obtain ⟨s, hxs, hsw, hwz, _, _⟩ := hub_delta_nm2_dist3_path G x z w h_hub h_not_d2 hzw
  have hxs_ne : x ≠ s := fun h => G.loopless x (h ▸ hxs)
  have hzs_ne : z ≠ s := fun h => h_not_d2 (Or.inr (Or.inl (h ▸ hxs)))
  have hadj_zs : AdjG2 G z s := ⟨hzs_ne, Or.inr ⟨w, hzw, G.symm s w hsw⟩⟩
  have hadj_sx : AdjG2 G s x := ⟨hxs_ne.symm, Or.inl (G.symm x s hxs)⟩
  cases hdec u z with
  | inl huz =>
    rw [huz]
    cases hdec v z with
    | inl hvz =>
      rw [hvz]
      exact Or.inl (Or.inl rfl)
    | inr hvz =>
      cases distLe2_to_eq_or_adjG2 (h_hub v hvz) (hdec x v) with
      | inl hxv =>
        rw [← hxv]
        exact Or.inl (Or.inr (Or.inr ⟨s, hadj_zs, hadj_sx⟩))
      | inr hadj_xv =>
        exact Or.inr ⟨s, x, hadj_zs, hadj_sx, hadj_xv⟩
  | inr huz =>
    cases hdec v z with
    | inl hvz =>
      rw [hvz]
      cases distLe2_to_eq_or_adjG2 (h_hub u huz) (hdec x u) with
      | inl hxu =>
        rw [← hxu]
        exact Or.inl (Or.inr (Or.inr ⟨s, adjG2_symm hadj_sx, adjG2_symm hadj_zs⟩))
      | inr hadj_xu =>
        exact Or.inr ⟨x, s, adjG2_symm hadj_xu, adjG2_symm hadj_sx, adjG2_symm hadj_zs⟩
    | inr hvz =>
      cases distLe2_to_eq_or_adjG2 (h_hub u huz) (hdec x u) with
      | inl hxu =>
        rw [← hxu]
        cases distLe2_to_eq_or_adjG2 (h_hub v hvz) (hdec x v) with
        | inl hxv => exact Or.inl (Or.inl hxv)
        | inr hadj_xv => exact Or.inl (Or.inr (Or.inl hadj_xv))
      | inr hadj_xu =>
        cases distLe2_to_eq_or_adjG2 (h_hub v hvz) (hdec x v) with
        | inl hxv =>
          rw [← hxv]
          exact Or.inl (Or.inr (Or.inl (adjG2_symm hadj_xu)))
        | inr hadj_xv =>
          exact Or.inl (Or.inr (Or.inr ⟨x, adjG2_symm hadj_xu, hadj_xv⟩))

theorem hub_cds_star_plus_w_dominates {V : Type} (G : SGraph V) (x z w : V)
    (h_hub : ∀ v : V, v ≠ z → DistLe2 G x v)
    (hzw : G.adj z w)
    (hdec : ∀ a b : V, a = b ∨ a ≠ b) :
    ∀ v : V, (v = x ∨ v = w ∨ G.adj x v) ∨
      ∃ d : V, (d = x ∨ d = w ∨ G.adj x d) ∧ G.adj d v := by
  intro v
  cases hdec v z with
  | inl hvz =>
    subst hvz
    exact Or.inr ⟨w, Or.inr (Or.inl rfl), G.symm v w hzw⟩
  | inr hvz =>
    cases h_hub v hvz with
    | inl hvx => exact Or.inl (Or.inl hvx.symm)
    | inr h2 =>
      cases h2 with
      | inl hxv => exact Or.inl (Or.inr (Or.inr hxv))
      | inr hex =>
        obtain ⟨s, hxs, hsv⟩ := hex
        exact Or.inr ⟨s, Or.inr (Or.inr hxs), hsv⟩

theorem hub_cds_domain_filter_sound (n s gc kc : Nat)
    (hub1 : gc ≤ s + 2) (hub2 : gc ≤ n - s) (hs : s ≤ n) (hkc : kc ≤ gc) :
    kc ≤ s + 2 ∧ s + kc ≤ n := by
  have h1 : kc ≤ s + 2 := Nat.le_trans hkc hub1
  have h2 : kc ≤ n - s := Nat.le_trans hkc hub2
  have h3 : s + kc ≤ s + (n - s) := Nat.add_le_add_left h2 s
  have hns : s + (n - s) = n := by
    rw [Nat.add_comm s (n - s)]
    exact Nat.sub_add_cancel hs
  rw [hns] at h3
  exact ⟨h1, h3⟩

private theorem slack4_base (m : Nat) :
    2 * (2 * m + 4) + 4 = 4 * (m + 3) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : 2 * (2 * (m + 1) + 4) + 4 = (2 * (2 * m + 4) + 4) + 4 := rfl
    have hrhs : 4 * ((m + 1) + 3) = 4 * (m + 3) + 4 := rfl
    rw [hstep, ih, hrhs]

private theorem slack4_step_m (m : Nat) :
    2 * ((2 * m + 5) + 1) = 4 * (m + 3) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : 2 * ((2 * (m + 1) + 5) + 1) = 2 * ((2 * m + 5) + 1) + 4 := rfl
    have hrhs : 4 * ((m + 1) + 3) = 4 * (m + 3) + 4 := rfl
    rw [hstep, ih, hrhs]

private theorem slack4_core (m k : Nat) :
    2 * (k * (2 * m + 5) + (2 * m + 4 + k)) + 4 = 4 * ((m + 3) * (k + 1)) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    have h1 : (m + 3) * 1 = m + 3 := Nat.mul_one (m + 3)
    rw [h1]
    exact slack4_base m
  | succ k ih =>
    have hk_expand : (k + 1) * (2 * m + 5) + (2 * m + 4 + (k + 1)) =
        (k * (2 * m + 5) + (2 * m + 4 + k)) + ((2 * m + 5) + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      calc (k * (2 * m + 5) + (2 * m + 5)) + ((2 * m + 4 + k) + 1)
          = k * (2 * m + 5) + ((2 * m + 5) + ((2 * m + 4 + k) + 1)) := Nat.add_assoc _ _ _
        _ = k * (2 * m + 5) + (((2 * m + 5) + (2 * m + 4 + k)) + 1) := by
            rw [← Nat.add_assoc (2 * m + 5) (2 * m + 4 + k) 1]
        _ = k * (2 * m + 5) + (((2 * m + 4 + k) + (2 * m + 5)) + 1) := by
            rw [Nat.add_comm (2 * m + 5) (2 * m + 4 + k)]
        _ = k * (2 * m + 5) + ((2 * m + 4 + k) + ((2 * m + 5) + 1)) := by
            rw [Nat.add_assoc (2 * m + 4 + k) (2 * m + 5) 1]
        _ = (k * (2 * m + 5) + (2 * m + 4 + k)) + ((2 * m + 5) + 1) := (Nat.add_assoc _ _ _).symm
    rw [hk_expand, Nat.mul_add]
    have hlhs : (2 * (k * (2 * m + 5) + (2 * m + 4 + k)) + 2 * ((2 * m + 5) + 1)) + 4 =
        (2 * (k * (2 * m + 5) + (2 * m + 4 + k)) + 4) + 2 * ((2 * m + 5) + 1) := by
      rw [Nat.add_assoc, Nat.add_comm (2 * ((2 * m + 5) + 1)) 4, ← Nat.add_assoc]
    rw [hlhs, ih, slack4_step_m m, ← Nat.mul_add]
    rfl

theorem wowii184_dnm2_exact_slack_eq_4 (n k : Nat) (hn : 4 ≤ n) :
    (n - 2) * (k + 1) * (n - 1) + 2 * (k * (2 * n - 3) + (2 * n - 4 + k)) + 4 =
      (n + 2) * (k + 1) * (n - 1) := by
  obtain ⟨m, rfl⟩ := exists_offset_of_le hn
  have hn2 : (m + 4) - 2 = m + 2 := rfl
  have hn1 : (m + 4) - 1 = m + 3 := rfl
  have hnp2 : (m + 4) + 2 = (m + 2) + 4 := rfl
  have h2n3 : 2 * (m + 4) - 3 = 2 * m + 5 := rfl
  have h2n4 : 2 * (m + 4) - 4 = 2 * m + 4 := rfl
  rw [hn2, hn1, hnp2, h2n3, h2n4]
  rw [Nat.add_mul (m + 2) 4 (k + 1), Nat.add_mul ((m + 2) * (k + 1)) (4 * (k + 1)) (m + 3)]
  rw [Nat.add_assoc ((m + 2) * (k + 1) * (m + 3))]
  have hmul : 4 * (k + 1) * (m + 3) = 4 * ((m + 3) * (k + 1)) := by
    rw [Nat.mul_assoc 4 (k + 1) (m + 3), Nat.mul_comm (k + 1) (m + 3)]
  rw [hmul, slack4_core m k]

theorem c183_residual_closes_wowii184_dnm2 (n Ls gc b rad2 : Nat)
    (hn : 2 ≤ n) (hL : Ls + gc = n) (hrad : 2 ≤ rad2)
    (hc183 : (n - 2) + 2 * rad2 ≤ Ls + b) :
    gc + 2 ≤ b ∧ n + 2 ≤ Ls + b := by
  have h2r : 4 ≤ 2 * rad2 := Nat.mul_le_mul_left 2 hrad
  have hn2 : (n - 2) + 4 = n + 2 := by
    obtain ⟨m, rfl⟩ := exists_offset_of_le hn
    rfl
  have hnp2 : n + 2 ≤ Ls + b := by
    rw [← hn2]
    exact Nat.le_trans (Nat.add_le_add_left h2r (n - 2)) hc183
  have hlg : Ls + (gc + 2) ≤ Ls + b := by
    have e : Ls + (gc + 2) = n + 2 := by
      rw [← Nat.add_assoc Ls gc 2, hL]
    rw [e]
    exact hnp2
  exact ⟨add_le_cancel_left hlg, hnp2⟩

structure Col4 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool

def col4Weight (c : Col4) : Nat :=
  c.b0.toNat + c.b1.toNat + c.b2.toNat + c.b3.toNat

def col4PairSum (c : Col4) : Nat :=
  (c.b0 && c.b1).toNat + (c.b0 && c.b2).toNat + (c.b0 && c.b3).toNat +
  (c.b1 && c.b2).toNat + (c.b1 && c.b3).toNat + (c.b2 && c.b3).toNat

theorem col4_weight_ge2_pairSum_ge1 (c : Col4) (hw : 2 ≤ col4Weight c) :
    1 ≤ col4PairSum c := by
  cases c with
  | mk b0 b1 b2 b3 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3
    · nomatch hw
    · nomatch hw
    · nomatch hw
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · nomatch hw
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · nomatch hw
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.zero_le _)

def sumPair01 : List Col4 → Nat
  | [] => 0
  | c :: cs => (c.b0 && c.b1).toNat + sumPair01 cs

def sumPair02 : List Col4 → Nat
  | [] => 0
  | c :: cs => (c.b0 && c.b2).toNat + sumPair02 cs

def sumPair03 : List Col4 → Nat
  | [] => 0
  | c :: cs => (c.b0 && c.b3).toNat + sumPair03 cs

def sumPair12 : List Col4 → Nat
  | [] => 0
  | c :: cs => (c.b1 && c.b2).toNat + sumPair12 cs

def sumPair13 : List Col4 → Nat
  | [] => 0
  | c :: cs => (c.b1 && c.b3).toNat + sumPair13 cs

def sumPair23 : List Col4 → Nat
  | [] => 0
  | c :: cs => (c.b2 && c.b3).toNat + sumPair23 cs

def totalCol4Pairs : List Col4 → Nat
  | [] => 0
  | c :: cs => col4PairSum c + totalCol4Pairs cs

private theorem totalCol4Pairs_ge_len : ∀ (cols : List Col4),
    (∀ c ∈ cols, 2 ≤ col4Weight c) → cols.length ≤ totalCol4Pairs cols
  | [], _ => Nat.zero_le 0
  | c :: cs, hall => by
    have hc : 1 ≤ col4PairSum c := col4_weight_ge2_pairSum_ge1 c (hall c (List.Mem.head cs))
    have hcs : cs.length ≤ totalCol4Pairs cs :=
      totalCol4Pairs_ge_len cs (fun x hx => hall x (List.Mem.tail c hx))
    have hsum := Nat.add_le_add hc hcs
    rw [Nat.add_comm 1 cs.length] at hsum
    exact hsum

private theorem totalCol4Pairs_le_bounds : ∀ (cols : List Col4),
    totalCol4Pairs cols ≤
      sumPair01 cols + sumPair02 cols + sumPair03 cols +
      sumPair12 cols + sumPair13 cols + sumPair23 cols
  | [] => Nat.le_refl 0
  | c :: cs => by
    have ih := totalCol4Pairs_le_bounds cs
    have heq :
        ((c.b0 && c.b1).toNat + sumPair01 cs) +
        ((c.b0 && c.b2).toNat + sumPair02 cs) +
        ((c.b0 && c.b3).toNat + sumPair03 cs) +
        ((c.b1 && c.b2).toNat + sumPair12 cs) +
        ((c.b1 && c.b3).toNat + sumPair13 cs) +
        ((c.b2 && c.b3).toNat + sumPair23 cs) =
        col4PairSum c +
          (sumPair01 cs + sumPair02 cs + sumPair03 cs +
           sumPair12 cs + sumPair13 cs + sumPair23 cs) := by
      unfold col4PairSum
      ac_rfl
    show col4PairSum c + totalCol4Pairs cs ≤
        ((c.b0 && c.b1).toNat + sumPair01 cs) +
        ((c.b0 && c.b2).toNat + sumPair02 cs) +
        ((c.b0 && c.b3).toNat + sumPair03 cs) +
        ((c.b1 && c.b2).toNat + sumPair12 cs) +
        ((c.b1 && c.b3).toNat + sumPair13 cs) +
        ((c.b2 && c.b3).toNat + sumPair23 cs)
    rw [heq]
    exact Nat.add_le_add_left ih (col4PairSum c)

theorem core_p1_4x14_unsat_constructive (cols : List Col4)
    (hlen : 13 ≤ cols.length)
    (hcol : ∀ c ∈ cols, 2 ≤ col4Weight c)
    (hp01 : sumPair01 cols ≤ 2) (hp02 : sumPair02 cols ≤ 2) (hp03 : sumPair03 cols ≤ 2)
    (hp12 : sumPair12 cols ≤ 2) (hp13 : sumPair13 cols ≤ 2) (hp23 : sumPair23 cols ≤ 2) :
    False := by
  have h1 : 13 ≤ totalCol4Pairs cols := Nat.le_trans hlen (totalCol4Pairs_ge_len cols hcol)
  have h2 : totalCol4Pairs cols ≤
      sumPair01 cols + sumPair02 cols + sumPair03 cols +
      sumPair12 cols + sumPair13 cols + sumPair23 cols := totalCol4Pairs_le_bounds cols
  have hcap :
      sumPair01 cols + sumPair02 cols + sumPair03 cols +
      sumPair12 cols + sumPair13 cols + sumPair23 cols ≤ 12 :=
    Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add hp01 hp02) hp03) hp12) hp13) hp23
  have hbad : 13 ≤ 12 := Nat.le_trans h1 (Nat.le_trans h2 hcap)
  nomatch hbad

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRange_zero : ∀ C : Nat, sumRange (fun _ => 0) C = 0
  | 0 => rfl
  | c + 1 => by
    show sumRange (fun _ => 0) c + 0 = 0
    rw [sumRange_zero c]

private theorem sumRange_add (f g : Nat → Nat) : ∀ n : Nat,
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n
  | 0 => rfl
  | n + 1 => by
    unfold sumRange
    rw [sumRange_add f g n]
    ac_rfl

private theorem sumRange_le_const (f : Nat → Nat) (k : Nat) : ∀ n : Nat,
    (∀ i : Nat, i < n → f i ≤ k) → sumRange f n ≤ n * k
  | 0, _ => by rw [Nat.zero_mul]; exact Nat.le_refl 0
  | n + 1, h => by
    unfold sumRange
    have ih := sumRange_le_const f k n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hlast := h n (Nat.lt_succ_self n)
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add ih hlast

private theorem sumRange_ge_const (f : Nat → Nat) (k : Nat) : ∀ n : Nat,
    (∀ i : Nat, i < n → k ≤ f i) → n * k ≤ sumRange f n
  | 0, _ => by rw [Nat.zero_mul]; exact Nat.le_refl 0
  | n + 1, h => by
    unfold sumRange
    have ih := sumRange_ge_const f k n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hlast := h n (Nat.lt_succ_self n)
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add ih hlast

theorem fubini_binary_matrix_sum (M : Nat → Nat → Bool) (R C : Nat) :
    sumRange (fun c => sumRange (fun r => (M r c).toNat) R) C =
      sumRange (fun r => sumRange (fun c => (M r c).toNat) C) R := by
  induction R with
  | zero =>
    have h0 : (fun c => sumRange (fun r => (M r c).toNat) 0) = (fun _ => 0) := rfl
    rw [h0, sumRange_zero C]
    rfl
  | succ r ihr =>
    have hsplit : (fun c => sumRange (fun i => (M i c).toNat) (r + 1)) =
        (fun c => sumRange (fun i => (M i c).toNat) r + (M r c).toNat) := rfl
    rw [hsplit, sumRange_add]
    rw [ihr]
    rfl

theorem core_p5_8x5_unsat_constructive (M : Nat → Nat → Bool)
    (hcol : ∀ c : Nat, c < 5 → 4 ≤ sumRange (fun r => (M r c).toNat) 8)
    (hrow : ∀ r : Nat, r < 8 → sumRange (fun c => (M r c).toNat) 5 ≤ 2) :
    False := by
  have hge : 5 * 4 ≤ sumRange (fun c => sumRange (fun r => (M r c).toNat) 8) 5 :=
    sumRange_ge_const (fun c => sumRange (fun r => (M r c).toNat) 8) 4 5 hcol
  have hle : sumRange (fun r => sumRange (fun c => (M r c).toNat) 5) 8 ≤ 8 * 2 :=
    sumRange_le_const (fun r => sumRange (fun c => (M r c).toNat) 5) 2 8 hrow
  rw [fubini_binary_matrix_sum M 8 5] at hge
  have hbad : 20 ≤ 16 := Nat.le_trans hge hle
  nomatch hbad

def bWeight : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + bWeight bs

def bPairs : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then bWeight bs else 0) + bPairs bs

def bTriples : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then bPairs bs else 0) + bTriples bs

private theorem weight_ge2_pairs_ge1 : ∀ (l : List Bool), 2 ≤ bWeight l → 1 ≤ bPairs l
  | [], h => nomatch h
  | false :: bs, h => by
    unfold bWeight at h
    rw [Bool.toNat_false, Nat.zero_add] at h
    show 1 ≤ 0 + bPairs bs
    rw [Nat.zero_add]
    exact weight_ge2_pairs_ge1 bs h
  | true :: bs, h => by
    unfold bWeight at h
    rw [Bool.toNat_true] at h
    have h1 : 1 ≤ bWeight bs := add_le_cancel_left (k := 1) h
    show 1 ≤ bWeight bs + bPairs bs
    exact Nat.le_trans h1 (Nat.le_add_right (bWeight bs) (bPairs bs))

private theorem weight_ge3_pairs_ge3 : ∀ (l : List Bool), 3 ≤ bWeight l → 3 ≤ bPairs l
  | [], h => nomatch h
  | false :: bs, h => by
    unfold bWeight at h
    rw [Bool.toNat_false, Nat.zero_add] at h
    show 3 ≤ 0 + bPairs bs
    rw [Nat.zero_add]
    exact weight_ge3_pairs_ge3 bs h
  | true :: bs, h => by
    unfold bWeight at h
    rw [Bool.toNat_true] at h
    have h2 : 2 ≤ bWeight bs := add_le_cancel_left (k := 1) h
    have hp1 : 1 ≤ bPairs bs := weight_ge2_pairs_ge1 bs h2
    show 3 ≤ bWeight bs + bPairs bs
    exact Nat.add_le_add h2 hp1

private theorem weight_ge3_triples_ge1 : ∀ (l : List Bool), 3 ≤ bWeight l → 1 ≤ bTriples l
  | [], h => nomatch h
  | false :: bs, h => by
    unfold bWeight at h
    rw [Bool.toNat_false, Nat.zero_add] at h
    show 1 ≤ 0 + bTriples bs
    rw [Nat.zero_add]
    exact weight_ge3_triples_ge1 bs h
  | true :: bs, h => by
    unfold bWeight at h
    rw [Bool.toNat_true] at h
    have h2 : 2 ≤ bWeight bs := add_le_cancel_left (k := 1) h
    have hp1 : 1 ≤ bPairs bs := weight_ge2_pairs_ge1 bs h2
    show 1 ≤ bPairs bs + bTriples bs
    exact Nat.le_trans hp1 (Nat.le_add_right (bPairs bs) (bTriples bs))

theorem weight_ge4_triples_ge4 : ∀ (l : List Bool), 4 ≤ bWeight l → 4 ≤ bTriples l
  | [], h => nomatch h
  | false :: bs, h => by
    unfold bWeight at h
    rw [Bool.toNat_false, Nat.zero_add] at h
    show 4 ≤ 0 + bTriples bs
    rw [Nat.zero_add]
    exact weight_ge4_triples_ge4 bs h
  | true :: bs, h => by
    unfold bWeight at h
    rw [Bool.toNat_true] at h
    have h3 : 3 ≤ bWeight bs := add_le_cancel_left (k := 1) h
    have hp3 : 3 ≤ bPairs bs := weight_ge3_pairs_ge3 bs h3
    have ht1 : 1 ≤ bTriples bs := weight_ge3_triples_ge1 bs h3
    show 4 ≤ bPairs bs + bTriples bs
    exact Nat.add_le_add hp3 ht1

def genPairs : List Nat → List (Nat × Nat)
  | [] => []
  | i :: is => (is.map (fun j => (i, j))) ++ genPairs is

def genTriples : List Nat → List (Nat × Nat × Nat)
  | [] => []
  | i :: is => ((genPairs is).map (fun p => (i, p.1, p.2))) ++ genTriples is

def sumSingleHits (f : Nat → Bool) : List Nat → Nat
  | [] => 0
  | i :: is => (f i).toNat + sumSingleHits f is

def sumPairHits (f : Nat → Bool) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => (f p.1 && f p.2).toNat + sumPairHits f ps

def sumTripleHits (f : Nat → Bool) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | t :: ts => ((f t.1 && f t.2.1) && f t.2.2).toNat + sumTripleHits f ts

private theorem sumPairHits_append (f : Nat → Bool) : ∀ l1 l2 : List (Nat × Nat),
    sumPairHits f (l1 ++ l2) = sumPairHits f l1 + sumPairHits f l2
  | [], l2 => by
    show sumPairHits f l2 = 0 + sumPairHits f l2
    rw [Nat.zero_add]
  | p :: ps, l2 => by
    show (f p.1 && f p.2).toNat + sumPairHits f (ps ++ l2) =
      ((f p.1 && f p.2).toNat + sumPairHits f ps) + sumPairHits f l2
    rw [sumPairHits_append f ps l2, Nat.add_assoc]

private theorem sumTripleHits_append (f : Nat → Bool) : ∀ l1 l2 : List (Nat × Nat × Nat),
    sumTripleHits f (l1 ++ l2) = sumTripleHits f l1 + sumTripleHits f l2
  | [], l2 => by
    show sumTripleHits f l2 = 0 + sumTripleHits f l2
    rw [Nat.zero_add]
  | t :: ts, l2 => by
    show ((f t.1 && f t.2.1) && f t.2.2).toNat + sumTripleHits f (ts ++ l2) =
      (((f t.1 && f t.2.1) && f t.2.2).toNat + sumTripleHits f ts) + sumTripleHits f l2
    rw [sumTripleHits_append f ts l2, Nat.add_assoc]

private theorem sumSingleHits_eq_bWeight (f : Nat → Bool) : ∀ is : List Nat,
    sumSingleHits f is = bWeight (is.map f)
  | [] => rfl
  | i :: is => by
    show (f i).toNat + sumSingleHits f is = (f i).toNat + bWeight (is.map f)
    rw [sumSingleHits_eq_bWeight f is]

private theorem sumPairHits_map_head (f : Nat → Bool) (i : Nat) : ∀ is : List Nat,
    sumPairHits f (is.map (fun j => (i, j))) = (if f i then sumSingleHits f is else 0)
  | [] => by cases f i <;> rfl
  | j :: js => by
    show (f i && f j).toNat + sumPairHits f (js.map (fun k => (i, k))) = _
    rw [sumPairHits_map_head f i js]
    cases f i <;> rfl

private theorem sumPairHits_genPairs_eq_bPairs (f : Nat → Bool) : ∀ is : List Nat,
    sumPairHits f (genPairs is) = bPairs (is.map f)
  | [] => rfl
  | i :: is => by
    show sumPairHits f ((is.map (fun j => (i, j))) ++ genPairs is) =
      (if f i then bWeight (is.map f) else 0) + bPairs (is.map f)
    rw [sumPairHits_append, sumPairHits_map_head, sumSingleHits_eq_bWeight,
        sumPairHits_genPairs_eq_bPairs f is]

private theorem sumTripleHits_map_head (f : Nat → Bool) (i : Nat) : ∀ ps : List (Nat × Nat),
    sumTripleHits f (ps.map (fun p => (i, p.1, p.2))) = (if f i then sumPairHits f ps else 0)
  | [] => by cases f i <;> rfl
  | p :: ps => by
    show ((f i && f p.1) && f p.2).toNat + sumTripleHits f (ps.map (fun q => (i, q.1, q.2))) = _
    rw [sumTripleHits_map_head f i ps]
    cases f i <;> rfl

private theorem sumTripleHits_genTriples_eq_bTriples (f : Nat → Bool) : ∀ is : List Nat,
    sumTripleHits f (genTriples is) = bTriples (is.map f)
  | [] => rfl
  | i :: is => by
    show sumTripleHits f (((genPairs is).map (fun p => (i, p.1, p.2))) ++ genTriples is) =
      (if f i then bPairs (is.map f) else 0) + bTriples (is.map f)
    rw [sumTripleHits_append, sumTripleHits_map_head, sumPairHits_genPairs_eq_bPairs,
        sumTripleHits_genTriples_eq_bTriples f is]

def univ8 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
def allTriples8 : List (Nat × Nat × Nat) := genTriples univ8

private theorem sumTripleHits_over_family (S : Nat → Nat → Bool) :
    ∀ (Q : Nat) (ts : List (Nat × Nat × Nat)),
      sumRange (fun q => sumTripleHits (S q) ts) Q =
        ts.foldr (fun t acc => sumRange (fun q => ((S q t.1 && S q t.2.1) && S q t.2.2).toNat) Q + acc) 0
  | Q, [] => sumRange_zero Q
  | Q, t :: ts => by
    have hsplit : (fun q => sumTripleHits (S q) (t :: ts)) =
        (fun q => ((S q t.1 && S q t.2.1) && S q t.2.2).toNat + sumTripleHits (S q) ts) := rfl
    rw [hsplit, sumRange_add, sumTripleHits_over_family S Q ts]
    rfl

private theorem foldr_le_len : ∀ (ts : List (Nat × Nat × Nat)) (g : (Nat × Nat × Nat) → Nat),
    (∀ t ∈ ts, g t ≤ 1) →
      ts.foldr (fun t acc => g t + acc) 0 ≤ ts.length
  | [], _, _ => Nat.le_refl 0
  | t :: ts, g, hall => by
    have ht : g t ≤ 1 := hall t (List.Mem.head ts)
    have hts : ts.foldr (fun x acc => g x + acc) 0 ≤ ts.length :=
      foldr_le_len ts g (fun x hx => hall x (List.Mem.tail t hx))
    have hsum := Nat.add_le_add ht hts
    rw [Nat.add_comm 1 ts.length] at hsum
    exact hsum

theorem core_p4_8x15_unsat_constructive (S : Nat → Nat → Bool)
    (hweight : ∀ q : Nat, q < 15 → 4 ≤ bWeight (univ8.map (S q)))
    (hpack : ∀ t ∈ allTriples8,
      sumRange (fun q => ((S q t.1 && S q t.2.1) && S q t.2.2).toNat) 15 ≤ 1) :
    False := by
  have hrow : ∀ q : Nat, q < 15 → 4 ≤ sumTripleHits (S q) allTriples8 := by
    intro q hq
    unfold allTriples8
    rw [sumTripleHits_genTriples_eq_bTriples (S q) univ8]
    exact weight_ge4_triples_ge4 (univ8.map (S q)) (hweight q hq)
  have hge : 15 * 4 ≤ sumRange (fun q => sumTripleHits (S q) allTriples8) 15 :=
    sumRange_ge_const (fun q => sumTripleHits (S q) allTriples8) 4 15 hrow
  rw [sumTripleHits_over_family S 15 allTriples8] at hge
  have hle : allTriples8.foldr
      (fun t acc => sumRange (fun q => ((S q t.1 && S q t.2.1) && S q t.2.2).toNat) 15 + acc) 0 ≤
      allTriples8.length :=
    foldr_le_len allTriples8
      (fun t => sumRange (fun q => ((S q t.1 && S q t.2.1) && S q t.2.2).toNat) 15) hpack
  have hlen : allTriples8.length = 56 := rfl
  rw [hlen] at hle
  have hbad : 60 ≤ 56 := Nat.le_trans hge hle
  nomatch hbad

#print axioms strictMono_primeGap_exact
#print axioms weak_prime_iff_gap_increase
#print axioms strong_prime_iff_gap_decrease
#print axioms balanced_prime_iff_gap_equal
#print axioms unit_step_darboux_zero_crossing
#print axioms a0_convention_conjecture1_invariant
#print axioms hub_delta_nm2_dist3_path
#print axioms hub_delta_nm2_ecc_g2_hub_le_2
#print axioms hub_delta_nm2_deg_g2_z_ge_2
#print axioms hub_delta_nm2_diam_g2_le_3
#print axioms hub_cds_star_plus_w_dominates
#print axioms hub_cds_domain_filter_sound
#print axioms wowii184_dnm2_exact_slack_eq_4
#print axioms c183_residual_closes_wowii184_dnm2
#print axioms col4_weight_ge2_pairSum_ge1
#print axioms core_p1_4x14_unsat_constructive
#print axioms fubini_binary_matrix_sum
#print axioms core_p5_8x5_unsat_constructive
#print axioms weight_ge4_triples_ge4
#print axioms core_p4_8x15_unsat_constructive

end Coi0Oeis92243Wowii184Zar14x20
