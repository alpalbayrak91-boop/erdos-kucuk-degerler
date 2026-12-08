-- SPDX-License-Identifier: MIT
/-!
# KONU-12 Dalga-15: Path-Comparison Potential-Free Suffix-Walk Soundness &
# Time-Discounted Monotonicity Dichotomy, 126-Year Sleeping-Beauty Citation
# Metrology, and S_3-Weyl Correlated Panel Voting Chambers & Rogan-Gladen Fusion

Pure-Init Lean 4.36.0 formalization (`--trust=0 -DwarningAsError=true`),
zero unproved obligations, zero kernel-reflection shortcuts, zero `Classical`, zero ASCII-36.
-/

namespace Konu12Dalga15

macro "poly_nat" : tactic =>
  `(tactic| (
    simp only [Nat.mul_add, Nat.add_mul,
               Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
               Nat.one_mul, Nat.mul_one,
               Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
               Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]))

/-! ## Section A: Path-Comparison Model, Suffix-Walk Reweighting & Discounted Dichotomy -/

def additivePathCost : List Int -> Int
  | [] => 0
  | w :: ws => w + additivePathCost ws

theorem additivePathCost_append (p1 p2 : List Int) :
    additivePathCost (p1 ++ p2) = additivePathCost p1 + additivePathCost p2 := by
  induction p1 with
  | nil => simp [additivePathCost]
  | cons w ws ih =>
    simp only [List.cons_append, additivePathCost, ih]
    omega

theorem additive_left_monotone (pref p1 p2 : List Int)
    (h : additivePathCost p1 <= additivePathCost p2) :
    additivePathCost (pref ++ p1) <= additivePathCost (pref ++ p2) := by
  rw [additivePathCost_append, additivePathCost_append]
  omega

theorem additive_right_monotone (suff p1 p2 : List Int)
    (h : additivePathCost p1 <= additivePathCost p2) :
    additivePathCost (p1 ++ suff) <= additivePathCost (p2 ++ suff) := by
  rw [additivePathCost_append, additivePathCost_append]
  omega

theorem locally_shortest_prefix_necessary (p_pref q_pref : List Int) (e_last : Int)
    (hq : additivePathCost q_pref < additivePathCost p_pref) :
    additivePathCost (q_pref ++ [e_last]) < additivePathCost (p_pref ++ [e_last]) := by
  rw [additivePathCost_append, additivePathCost_append]
  omega

theorem locally_shortest_suffix_necessary (e_first : Int) (p_suff q_suff : List Int)
    (hq : additivePathCost q_suff < additivePathCost p_suff) :
    additivePathCost ([e_first] ++ q_suff) < additivePathCost ([e_first] ++ p_suff) := by
  rw [additivePathCost_append, additivePathCost_append]
  omega

theorem suffix_walk_same_target_iff (p1 p2 t_v : List Int) :
    additivePathCost (p1 ++ t_v) < additivePathCost (p2 ++ t_v) <->
      additivePathCost p1 < additivePathCost p2 := by
  rw [additivePathCost_append, additivePathCost_append]
  omega

theorem suffix_walk_nonneg_reduced_step (p_su : List Int) (w_uv : Int) (t_u t_v : List Int)
    (h_bf : additivePathCost t_u <= additivePathCost (w_uv :: t_v)) :
    additivePathCost (p_su ++ t_u) <= additivePathCost ((p_su ++ [w_uv]) ++ t_v) := by
  rw [List.append_assoc]
  rw [additivePathCost_append, additivePathCost_append]
  have hcons : [w_uv] ++ t_v = w_uv :: t_v := rfl
  rw [hcons]
  omega

theorem negative_cycle_strict_descent (p_base cyc t_s : List Int)
    (h_neg : additivePathCost cyc < 0) :
    additivePathCost ((p_base ++ cyc) ++ t_s) < additivePathCost (p_base ++ t_s) := by
  rw [additivePathCost_append, additivePathCost_append, additivePathCost_append]
  omega

def discDen (d : Int) : List Int -> Int
  | [] => 1
  | _ :: ws => d * discDen d ws

def discNum (g d : Int) : List Int -> Int
  | [] => 0
  | w :: ws => w * d * discDen d ws + g * discNum g d ws

def LeDisc (g d : Int) (p1 p2 : List Int) : Prop :=
  discNum g d p1 * discDen d p2 <= discNum g d p2 * discDen d p1

def LtDisc (g d : Int) (p1 p2 : List Int) : Prop :=
  discNum g d p1 * discDen d p2 < discNum g d p2 * discDen d p1

theorem discDen_pos (d : Int) (hd : 0 < d) (p : List Int) : 0 < discDen d p := by
  induction p with
  | nil => simp [discDen]
  | cons _ ws ih =>
    simp only [discDen]
    exact Int.mul_pos hd ih

theorem discounted_left_monotone (g d w : Int) (p1 p2 : List Int)
    (hg : 0 <= g) (hd : 0 <= d) (hle : LeDisc g d p1 p2) :
    LeDisc g d (w :: p1) (w :: p2) := by
  unfold LeDisc at *
  simp only [discNum, discDen]
  let D1 := discDen d p1
  let D2 := discDen d p2
  let N1 := discNum g d p1
  let N2 := discNum g d p2
  have hdg : 0 <= g * d := Int.mul_nonneg hg hd
  have hmul : (g * d) * (N1 * D2) <= (g * d) * (N2 * D1) :=
    Int.mul_le_mul_of_nonneg_left hle hdg
  have hL : (w * d * D1 + g * N1) * (d * D2) =
            (w * d * D1) * (d * D2) + (g * N1) * (d * D2) := Int.add_mul _ _ _
  have hR : (w * d * D2 + g * N2) * (d * D1) =
            (w * d * D2) * (d * D1) + (g * N2) * (d * D1) := Int.add_mul _ _ _
  have hbase : (w * d * D1) * (d * D2) = (w * d * D2) * (d * D1) := by
    calc ((w * d) * D1) * (d * D2)
        = (w * d) * (D1 * (d * D2)) := Int.mul_assoc (w * d) D1 (d * D2)
      _ = (w * d) * ((D1 * d) * D2) := by rw [<- Int.mul_assoc D1 d D2]
      _ = (w * d) * ((d * D1) * D2) := by rw [Int.mul_comm D1 d]
      _ = (w * d) * (D2 * (d * D1)) := by rw [Int.mul_comm (d * D1) D2]
      _ = ((w * d) * D2) * (d * D1) := (Int.mul_assoc (w * d) D2 (d * D1)).symm
  have h1 : (g * N1) * (d * D2) = (g * d) * (N1 * D2) := by
    calc (g * N1) * (d * D2)
        = g * (N1 * (d * D2)) := Int.mul_assoc g N1 (d * D2)
      _ = g * ((N1 * d) * D2) := by rw [<- Int.mul_assoc N1 d D2]
      _ = g * ((d * N1) * D2) := by rw [Int.mul_comm N1 d]
      _ = g * (d * (N1 * D2)) := by rw [Int.mul_assoc d N1 D2]
      _ = (g * d) * (N1 * D2) := (Int.mul_assoc g d (N1 * D2)).symm
  have h2 : (g * N2) * (d * D1) = (g * d) * (N2 * D1) := by
    calc (g * N2) * (d * D1)
        = g * (N2 * (d * D1)) := Int.mul_assoc g N2 (d * D1)
      _ = g * ((N2 * d) * D1) := by rw [<- Int.mul_assoc N2 d D1]
      _ = g * ((d * N2) * D1) := by rw [Int.mul_comm N2 d]
      _ = g * (d * (N2 * D1)) := by rw [Int.mul_assoc d N2 D1]
      _ = (g * d) * (N2 * D1) := (Int.mul_assoc g d (N2 * D1)).symm
  rw [hL, hR, hbase, h1, h2]
  omega

theorem discounted_right_monotone_violation_family (k : Int) (hk : 0 < k) :
    LtDisc 1 2 [5 * k] [3 * k, 5 * k] ∧
      LtDisc 1 2 ([3 * k, 5 * k] ++ [4 * k]) ([5 * k] ++ [4 * k]) := by
  unfold LtDisc
  simp only [List.cons_append, List.nil_append, discNum, discDen]
  omega

/-! ## Section B: Sleeping-Beauty Citation Metrology & Ke-2015 Sign Criterion -/

structure RatPair where
  num : Nat
  den : Nat

def ratAdd (a b : RatPair) : RatPair :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩

def harmonicBlock (start : Nat) : Nat -> RatPair
  | 0 => ⟨0, 1⟩
  | k + 1 => ratAdd (harmonicBlock start k) ⟨1, start + k⟩

theorem harmonicBlock_den_pos (start k : Nat) (hs : 0 < start) :
    0 < (harmonicBlock start k).den := by
  induction k with
  | zero => simp [harmonicBlock]
  | succ j ih =>
    simp only [harmonicBlock, ratAdd]
    exact Nat.mul_pos ih (by omega)

theorem harmonicBlock_lower_bound (start m_cap k : Nat)
    (hbound : forall j, j < k -> start + j <= m_cap) :
    k * (harmonicBlock start k).den <= m_cap * (harmonicBlock start k).num := by
  induction k with
  | zero => simp [harmonicBlock]
  | succ j ih =>
    have ih_prev : j * (harmonicBlock start j).den <= m_cap * (harmonicBlock start j).num :=
      ih (fun i hi => hbound i (Nat.lt_succ_of_lt hi))
    have hlast : start + j <= m_cap := hbound j (Nat.lt_succ_self j)
    simp only [harmonicBlock, ratAdd, Nat.one_mul]
    let Dj := (harmonicBlock start j).den
    let Nj := (harmonicBlock start j).num
    have h1 : (j * Dj) * (start + j) <= (m_cap * Nj) * (start + j) :=
      Nat.mul_le_mul_right (start + j) ih_prev
    have h2 : Dj * (start + j) <= Dj * m_cap :=
      Nat.mul_le_mul_left Dj hlast
    have hL : (j + 1) * (Dj * (start + j)) = (j * Dj) * (start + j) + Dj * (start + j) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have hR : m_cap * (Nj * (start + j) + Dj) = (m_cap * Nj) * (start + j) + Dj * m_cap := by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm m_cap Dj]
    change (j + 1) * (Dj * (start + j)) <= m_cap * (Nj * (start + j) + Dj)
    rw [hL, hR]
    omega

theorem cauchy_oresme_dyadic_half_bound (m : Nat) :
    (harmonicBlock (2 ^ m + 1) (2 ^ m)).den <= 2 * (harmonicBlock (2 ^ m + 1) (2 ^ m)).num := by
  have hpow_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hpow_succ : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
  have hb : (2 ^ m) * (harmonicBlock (2 ^ m + 1) (2 ^ m)).den <=
            (2 ^ (m + 1)) * (harmonicBlock (2 ^ m + 1) (2 ^ m)).num := by
    apply harmonicBlock_lower_bound
    intro j hj
    omega
  let D := (harmonicBlock (2 ^ m + 1) (2 ^ m)).den
  let N := (harmonicBlock (2 ^ m + 1) (2 ^ m)).num
  change (2 ^ m) * D <= (2 ^ (m + 1)) * N at hb
  have hL : (2 ^ m) * D = D * (2 ^ m) := Nat.mul_comm _ _
  have hR : (2 ^ (m + 1)) * N = (2 * N) * (2 ^ m) := by
    calc (2 ^ (m + 1)) * N
        = (2 ^ m * 2) * N := by rw [hpow_succ]
      _ = (2 * (2 ^ m)) * N := by rw [Nat.mul_comm (2 ^ m) 2]
      _ = 2 * ((2 ^ m) * N) := Nat.mul_assoc 2 (2 ^ m) N
      _ = 2 * (N * (2 ^ m)) := by rw [Nat.mul_comm (2 ^ m) N]
      _ = (2 * N) * (2 ^ m) := (Nat.mul_assoc 2 N (2 ^ m)).symm
  rw [hL, hR] at hb
  exact Nat.le_of_mul_le_mul_right hb hpow_pos

def invSqBlock (n : Nat) : Nat -> RatPair
  | 0 => ⟨0, 1⟩
  | k + 1 => ratAdd (invSqBlock n k) ⟨1, (n + k) * (n + k + 1)⟩

theorem invSqBlock_den_pos (n k : Nat) (hn : 0 < n) : 0 < (invSqBlock n k).den := by
  induction k with
  | zero => simp [invSqBlock]
  | succ j ih =>
    simp only [invSqBlock, ratAdd]
    have hp : 0 < (n + j) * (n + j + 1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.mul_pos ih hp

theorem invSqBlock_exact_telescope (n k : Nat) :
    (invSqBlock n k).num * (n * (n + k)) = k * (invSqBlock n k).den := by
  induction k with
  | zero => simp [invSqBlock]
  | succ j ih =>
    simp only [invSqBlock, ratAdd, Nat.one_mul]
    let Nj := (invSqBlock n j).num
    let Dj := (invSqBlock n j).den
    let A := n + j
    let B := n + j + 1
    have ih' : Nj * (n * A) = j * Dj := ih
    have hj1 : n + (j + 1) = B := by omega
    change (Nj * (A * B) + Dj) * (n * (n + (j + 1))) = (j + 1) * (Dj * (A * B))
    rw [hj1, Nat.add_mul]
    have h1 : (Nj * (A * B)) * (n * B) = (Nj * (n * A)) * (B * B) := by
      calc (Nj * (A * B)) * (n * B)
          = Nj * ((A * B) * (n * B)) := Nat.mul_assoc Nj (A * B) (n * B)
        _ = Nj * (((A * B) * n) * B) := by rw [<- Nat.mul_assoc (A * B) n B]
        _ = Nj * ((A * (B * n)) * B) := by rw [Nat.mul_assoc A B n]
        _ = Nj * ((A * (n * B)) * B) := by rw [Nat.mul_comm B n]
        _ = Nj * (((A * n) * B) * B) := by rw [<- Nat.mul_assoc A n B]
        _ = Nj * (((n * A) * B) * B) := by rw [Nat.mul_comm A n]
        _ = Nj * ((n * A) * (B * B)) := by rw [Nat.mul_assoc (n * A) B B]
        _ = (Nj * (n * A)) * (B * B) := (Nat.mul_assoc Nj (n * A) (B * B)).symm
    rw [h1, ih']
    have h2a : (j * Dj) * (B * B) = (Dj * B) * (j * B) := by
      calc (j * Dj) * (B * B)
          = (Dj * j) * (B * B) := by rw [Nat.mul_comm j Dj]
        _ = Dj * (j * (B * B)) := Nat.mul_assoc Dj j (B * B)
        _ = Dj * ((j * B) * B) := by rw [<- Nat.mul_assoc j B B]
        _ = Dj * (B * (j * B)) := by rw [Nat.mul_comm (j * B) B]
        _ = (Dj * B) * (j * B) := (Nat.mul_assoc Dj B (j * B)).symm
    have h2b : Dj * (n * B) = (Dj * B) * n := by
      calc Dj * (n * B)
          = Dj * (B * n) := by rw [Nat.mul_comm n B]
        _ = (Dj * B) * n := (Nat.mul_assoc Dj B n).symm
    have h2 : (j * Dj) * (B * B) + Dj * (n * B) = (Dj * B) * (j * B + n) := by
      rw [h2a, h2b, <- Nat.mul_add]
    have h3 : j * B + n = (j + 1) * A := by
      show j * (n + j + 1) + n = (j + 1) * (n + j)
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
      omega
    rw [h2, h3]
    calc (Dj * B) * ((j + 1) * A)
        = ((j + 1) * A) * (Dj * B) := Nat.mul_comm (Dj * B) ((j + 1) * A)
      _ = (j + 1) * (A * (Dj * B)) := Nat.mul_assoc (j + 1) A (Dj * B)
      _ = (j + 1) * ((A * Dj) * B) := by rw [<- Nat.mul_assoc A Dj B]
      _ = (j + 1) * ((Dj * A) * B) := by rw [Nat.mul_comm A Dj]
      _ = (j + 1) * (Dj * (A * B)) := by rw [Nat.mul_assoc Dj A B]

theorem invSqBlock_strict_horizon_bound (n k : Nat) (hn : 0 < n) :
    n * (invSqBlock n k).num < (invSqBlock n k).den := by
  have htel : (invSqBlock n k).num * (n * (n + k)) = k * (invSqBlock n k).den :=
    invSqBlock_exact_telescope n k
  have hden : 0 < (invSqBlock n k).den := invSqBlock_den_pos n k hn
  let Nk := (invSqBlock n k).num
  let Dk := (invSqBlock n k).den
  have hlt : k * Dk < (n + k) * Dk := Nat.mul_lt_mul_of_pos_right (by omega) hden
  have hL : Nk * (n * (n + k)) = (n * Nk) * (n + k) := by
    rw [<- Nat.mul_assoc, Nat.mul_comm Nk n]
  have hR : (n + k) * Dk = Dk * (n + k) := Nat.mul_comm _ _
  change Nk * (n * (n + k)) = k * Dk at htel
  rw [<- htel, hL, hR] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

theorem ke_flat_vs_true_factorization (l1 l2 c1 c2 : Int) :
    (l1 * c2 + l2 * c1) * (c1 + c2) - 2 * (l1 + l2) * (c1 * c2) =
      (c2 - c1) * (l1 * c2 - l2 * c1) := by
  have hL : (l1 * c2 + l2 * c1) * (c1 + c2) =
            (l1 * c2) * c1 + (l1 * c2) * c2 + (l2 * c1) * c1 + (l2 * c1) * c2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have hM : 2 * (l1 + l2) * (c1 * c2) = 2 * (l1 * (c1 * c2)) + 2 * (l2 * (c1 * c2)) := by
    rw [Int.mul_assoc, Int.add_mul, Int.mul_add]
  have hR : (c2 - c1) * (l1 * c2 - l2 * c1) =
            c2 * (l1 * c2) - c2 * (l2 * c1) - c1 * (l1 * c2) + c1 * (l2 * c1) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have e1 : (l1 * c2) * c1 = l1 * (c1 * c2) := by
    rw [Int.mul_assoc l1 c2 c1, Int.mul_comm c2 c1]
  have e2 : c1 * (l1 * c2) = l1 * (c1 * c2) := by
    rw [<- Int.mul_assoc c1 l1 c2, Int.mul_comm c1 l1, Int.mul_assoc l1 c1 c2]
  have e3 : (l2 * c1) * c2 = l2 * (c1 * c2) := Int.mul_assoc l2 c1 c2
  have e4 : c2 * (l2 * c1) = l2 * (c1 * c2) := by
    rw [Int.mul_comm c2 (l2 * c1), Int.mul_assoc l2 c1 c2]
  have e5 : c2 * (l1 * c2) = (l1 * c2) * c2 := Int.mul_comm _ _
  have e6 : c1 * (l2 * c1) = (l2 * c1) * c1 := Int.mul_comm _ _
  rw [hL, hM, hR, e1, e2, e3, e4, e5, e6]
  omega

theorem ke_flat_underestimates_convex_sleep (l1 l2 c1 c2 : Int)
    (hc : c1 < c2) (hconv : l2 * c1 < l1 * c2) :
    2 * (l1 + l2) * (c1 * c2) < (l1 * c2 + l2 * c1) * (c1 + c2) := by
  have hfac := ke_flat_vs_true_factorization l1 l2 c1 c2
  have hpos : 0 < (c2 - c1) * (l1 * c2 - l2 * c1) :=
    Int.mul_pos (by omega) (by omega)
  omega

theorem ke_flat_overestimates_subsecant_prefix (l1 l2 c1 c2 : Int)
    (hc : c1 < c2) (hsub : l1 * c2 < l2 * c1) :
    (l1 * c2 + l2 * c1) * (c1 + c2) < 2 * (l1 + l2) * (c1 * c2) := by
  have hfac := ke_flat_vs_true_factorization l1 l2 c1 c2
  have hpos : 0 < (c2 - c1) * (l2 * c1 - l1 * c2) :=
    Int.mul_pos (by omega) (by omega)
  have hneg : (c2 - c1) * (l1 * c2 - l2 * c1) = -((c2 - c1) * (l2 * c1 - l1 * c2)) := by
    have hsub2 : l1 * c2 - l2 * c1 = -(l2 * c1 - l1 * c2) := by omega
    rw [hsub2, Int.mul_neg]
  omega

theorem corpus_deflated_constant_propensity_invariance (s vol0 volt : Nat) :
    (s * volt) * vol0 = (s * vol0) * volt := by
  rw [Nat.mul_assoc s volt vol0, Nat.mul_comm volt vol0, <- Nat.mul_assoc s vol0 volt]

/-! ## Section C: S_3-Weyl Voting Chambers & Rogan-Gladen + Bayes Log-Odds Fusion -/

theorem even_clones_voting_wall_collapse (m j d_scale w_s v_s : Int)
    (hd : 0 < d_scale) (hw0 : 0 < w_s) (hw2 : w_s < 2 * d_scale)
    (hvs : v_s = 1 ∨ v_s = -1) :
    (0 < d_scale * (2 * j - 2 * m) + w_s * v_s) <-> (0 < (2 * j - 2 * m) + v_s) := by
  have hdiff_cases : j - m < 0 ∨ j - m = 0 ∨ 0 < j - m := by omega
  cases hvs with
  | inl hv1 =>
    rw [hv1]
    cases hdiff_cases with
    | inl hneg =>
      have hle : 2 * j - 2 * m <= -2 := by omega
      have hmul : d_scale * (2 * j - 2 * m) <= d_scale * (-2) :=
        Int.mul_le_mul_of_nonneg_left hle (by omega)
      omega
    | inr hrest =>
      cases hrest with
      | inl hzero =>
        have hz : 2 * j - 2 * m = 0 := by omega
        rw [hz]
        omega
      | inr hpos =>
        have hge : 2 <= 2 * j - 2 * m := by omega
        have hmul : d_scale * 2 <= d_scale * (2 * j - 2 * m) :=
          Int.mul_le_mul_of_nonneg_left hge (by omega)
        omega
  | inr hvm1 =>
    rw [hvm1]
    cases hdiff_cases with
    | inl hneg =>
      have hle : 2 * j - 2 * m <= -2 := by omega
      have hmul : d_scale * (2 * j - 2 * m) <= d_scale * (-2) :=
        Int.mul_le_mul_of_nonneg_left hle (by omega)
      omega
    | inr hrest =>
      cases hrest with
      | inl hzero =>
        have hz : 2 * j - 2 * m = 0 := by omega
        rw [hz]
        omega
      | inr hpos =>
        have hge : 2 <= 2 * j - 2 * m := by omega
        have hmul : d_scale * 2 <= d_scale * (2 * j - 2 * m) :=
          Int.mul_le_mul_of_nonneg_left hge (by omega)
        omega

def n2Chamber (k : Nat) : Nat := ((k + 3) * (k + 3)) / 4

def n3Unordered (k : Nat) : Nat :=
  (10 * (k * k * k) + 57 * (k * k) + 122 * k + 99) / 24

def cWall (k : Nat) : Nat :=
  if k % 2 = 0 then (5 * (k * k) + 18 * k + 16) / 8
  else (5 * (k * k) + 20 * k + 23) / 8

def cDiagOffset (r : Nat) : Nat :=
  if r = 0 then 6
  else if r = 1 then 13
  else if r = 2 then 8
  else if r = 3 then 9
  else if r = 4 then 10
  else 11

def cDiag (k : Nat) : Nat := (5 * k + cDiagOffset (k % 6)) / 6

def n3Ordered (k : Nat) : Nat :=
  if k % 2 = 0 then
    (10 * (k * k * k) + 102 * (k * k) + 324 * k + 240 + 8 * cDiagOffset (k % 6)) / 144
  else
    (10 * (k * k * k) + 102 * (k * k) + 342 * k + 306 + 8 * cDiagOffset (k % 6)) / 144

private theorem mul_add_div_exact (d q r : Nat) (hr : r < d) : (d * q + r) / d = q := by
  have hd : 0 < d := by omega
  have h1 : (r + d * q) / d = r / d + q := Nat.add_mul_div_left r q hd
  have h2 : r / d = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hr)
  have hcomm : d * q + r = r + d * q := Nat.add_comm _ _
  rw [hcomm, h1, h2, Nat.zero_add]

private theorem mul_div_exact (d q : Nat) (hd : 0 < d) : (d * q) / d = q := by
  have h0 : d * q = d * q + 0 := (Nat.add_zero _).symm
  rw [h0]
  exact mul_add_div_exact d q 0 hd

theorem n2_quarter_square_step2 (k : Nat) :
    n2Chamber (k + 2) = n2Chamber k + k + 4 := by
  unfold n2Chamber
  have hexp : (k + 2 + 3) * (k + 2 + 3) = (k + 3) * (k + 3) + 4 * (k + 4) := by
    have h5 : k + 2 + 3 = (k + 3) + 2 := by omega
    rw [h5, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  rw [hexp, Nat.add_mul_div_left _ _ (by omega)]
  omega

private theorem qq_even (q : Nat) : 2 ∣ (q * q + q) := by
  have hmod : q % 2 = 0 ∨ q % 2 = 1 := by omega
  let h := q / 2
  cases hmod with
  | inl hqe =>
    have hq2 : q = 2 * h := by omega
    refine ⟨h * (2 * h + 1), ?_⟩
    calc q * q + q
        = (2 * h) * (2 * h) + 2 * h := by rw [hq2]
      _ = (2 * h) * (2 * h + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 2 * (h * (2 * h + 1)) := Nat.mul_assoc 2 h (2 * h + 1)
  | inr hqo =>
    have hq2 : q = 2 * h + 1 := by omega
    refine ⟨(h + 1) * (2 * h + 1), ?_⟩
    have e1 : (2 * h + 1) * (2 * h + 1) + (2 * h + 1) = (2 * h + 2) * (2 * h + 1) := by
      calc (2 * h + 1) * (2 * h + 1) + (2 * h + 1)
          = (2 * h + 1) * (2 * h + 1) + 1 * (2 * h + 1) := by rw [Nat.one_mul]
        _ = ((2 * h + 1) + 1) * (2 * h + 1) := (Nat.add_mul (2 * h + 1) 1 (2 * h + 1)).symm
        _ = (2 * h + 2) * (2 * h + 1) := by rw [Nat.add_assoc]
    have e3 : 2 * h + 2 = 2 * (h + 1) := by omega
    calc q * q + q
        = (2 * h + 1) * (2 * h + 1) + (2 * h + 1) := by rw [hq2]
      _ = (2 * h + 2) * (2 * h + 1) := e1
      _ = (2 * (h + 1)) * (2 * h + 1) := by rw [e3]
      _ = 2 * ((h + 1) * (2 * h + 1)) := Nat.mul_assoc 2 (h + 1) (2 * h + 1)

private theorem sq_6q_plus (q r : Nat) :
    (6 * q + r) * (6 * q + r) = 36 * (q * q) + 12 * (r * q) + r * r := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have e1 : (6 * q) * (6 * q) = 36 * (q * q) := by
    calc (6 * q) * (6 * q) = 6 * (q * (6 * q)) := Nat.mul_assoc 6 q (6 * q)
      _ = 6 * ((6 * q) * q) := by rw [Nat.mul_comm q (6 * q)]
      _ = 6 * (6 * (q * q)) := by rw [Nat.mul_assoc 6 q q]
      _ = 36 * (q * q) := by rw [<- Nat.mul_assoc 6 6 (q * q)]
  have e2a : (6 * q) * r = 6 * (r * q) := by
    rw [Nat.mul_assoc 6 q r, Nat.mul_comm q r]
  have e2b : r * (6 * q) = 6 * (r * q) := by
    rw [<- Nat.mul_assoc r 6 q, Nat.mul_comm r 6, Nat.mul_assoc 6 r q]
  rw [e1, e2a, e2b]
  omega

private theorem cube_6q_plus (q r : Nat) :
    (6 * q + r) * (6 * q + r) * (6 * q + r) =
      216 * (q * q * q) + 108 * (r * (q * q)) + 18 * (r * r * q) + r * r * r := by
  rw [sq_6q_plus q r, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have e1 : (36 * (q * q)) * (6 * q) = 216 * (q * q * q) := by
    calc (36 * (q * q)) * (6 * q)
        = 36 * ((q * q) * (6 * q)) := Nat.mul_assoc 36 (q * q) (6 * q)
      _ = 36 * ((6 * q) * (q * q)) := by rw [Nat.mul_comm (q * q) (6 * q)]
      _ = 36 * (6 * (q * (q * q))) := by rw [Nat.mul_assoc 6 q (q * q)]
      _ = 36 * (6 * ((q * q) * q)) := by rw [Nat.mul_comm q (q * q)]
      _ = (36 * 6) * (q * q * q) := (Nat.mul_assoc 36 6 (q * q * q)).symm
      _ = 216 * (q * q * q) := rfl
  have e2 : (36 * (q * q)) * r = 36 * (r * (q * q)) := by
    calc (36 * (q * q)) * r
        = 36 * ((q * q) * r) := Nat.mul_assoc 36 (q * q) r
      _ = 36 * (r * (q * q)) := by rw [Nat.mul_comm (q * q) r]
  have e3 : (12 * (r * q)) * (6 * q) = 72 * (r * (q * q)) := by
    calc (12 * (r * q)) * (6 * q)
        = 12 * ((r * q) * (6 * q)) := Nat.mul_assoc 12 (r * q) (6 * q)
      _ = 12 * (r * (q * (6 * q))) := by rw [Nat.mul_assoc r q (6 * q)]
      _ = 12 * (r * ((6 * q) * q)) := by rw [Nat.mul_comm q (6 * q)]
      _ = 12 * (r * (6 * (q * q))) := by rw [Nat.mul_assoc 6 q q]
      _ = 12 * ((r * 6) * (q * q)) := by rw [<- Nat.mul_assoc r 6 (q * q)]
      _ = 12 * ((6 * r) * (q * q)) := by rw [Nat.mul_comm r 6]
      _ = 12 * (6 * (r * (q * q))) := by rw [Nat.mul_assoc 6 r (q * q)]
      _ = (12 * 6) * (r * (q * q)) := (Nat.mul_assoc 12 6 (r * (q * q))).symm
      _ = 72 * (r * (q * q)) := rfl
  have e4 : (12 * (r * q)) * r = 12 * (r * r * q) := by
    calc (12 * (r * q)) * r
        = 12 * ((r * q) * r) := Nat.mul_assoc 12 (r * q) r
      _ = 12 * (r * (q * r)) := by rw [Nat.mul_assoc r q r]
      _ = 12 * (r * (r * q)) := by rw [Nat.mul_comm q r]
      _ = 12 * ((r * r) * q) := by rw [<- Nat.mul_assoc r r q]
  have e5 : (r * r) * (6 * q) = 6 * (r * r * q) := by
    calc (r * r) * (6 * q)
        = ((r * r) * 6) * q := (Nat.mul_assoc (r * r) 6 q).symm
      _ = (6 * (r * r)) * q := by rw [Nat.mul_comm (r * r) 6]
      _ = 6 * ((r * r) * q) := Nat.mul_assoc 6 (r * r) q
  rw [e1, e2, e3, e4, e5]
  omega

private theorem poly_eval_6q (a3 a2 a1 a0 q r : Nat) :
    a3 * ((6 * q + r) * (6 * q + r) * (6 * q + r)) +
    a2 * ((6 * q + r) * (6 * q + r)) +
    a1 * (6 * q + r) + a0 =
    (a3 * 216) * (q * q * q) +
    (a3 * 108 * r + a2 * 36) * (q * q) +
    (a3 * 18 * (r * r) + a2 * 12 * r + a1 * 6) * q +
    (a3 * (r * r * r) + a2 * (r * r) + a1 * r + a0) := by
  rw [cube_6q_plus q r, sq_6q_plus q r]
  poly_nat

private theorem quad_eval_6q (a2 a1 a0 q r : Nat) :
    a2 * ((6 * q + r) * (6 * q + r)) + a1 * (6 * q + r) + a0 =
    (a2 * 36) * (q * q) + (a2 * 12 * r + a1 * 6) * q + (a2 * (r * r) + a1 * r + a0) := by
  rw [sq_6q_plus q r]
  poly_nat

private theorem factor_poly_no_u (d c3 c2 c1 c0 Q3 Q2 q : Nat) :
    (d * c3) * Q3 + (d * c2) * Q2 + (d * c1) * q + d * c0 =
    d * (c3 * Q3 + c2 * Q2 + c1 * q + c0) := by
  poly_nat

private theorem factor_poly_with_u (h_half c3 c2 c1 c0 Q3 Q2 q u rem : Nat)
    (hu : Q2 + q = 2 * u) :
    ((2 * h_half) * c3) * Q3 + ((2 * h_half) * c2 + h_half) * Q2 +
    ((2 * h_half) * c1 + h_half) * q + ((2 * h_half) * c0 + rem) =
    (2 * h_half) * (c3 * Q3 + c2 * Q2 + c1 * q + c0 + u) + rem := by
  have hu' : h_half * (2 * u) = h_half * Q2 + h_half * q := by
    rw [<- hu, Nat.mul_add]
  have hrhs : (2 * h_half) * (c3 * Q3 + c2 * Q2 + c1 * q + c0 + u) + rem =
              ((2 * h_half) * c3) * Q3 + ((2 * h_half) * c2) * Q2 +
              ((2 * h_half) * c1) * q + (2 * h_half) * c0 + h_half * (2 * u) + rem := by
    poly_nat
  rw [hrhs, hu']
  poly_nat

private theorem factor_poly_with_u_exact (h_half c3 c2 c1 c0 Q3 Q2 q u : Nat)
    (hu : Q2 + q = 2 * u) :
    ((2 * h_half) * c3) * Q3 + ((2 * h_half) * c2 + h_half) * Q2 +
    ((2 * h_half) * c1 + h_half) * q + (2 * h_half) * c0 =
    (2 * h_half) * (c3 * Q3 + c2 * Q2 + c1 * q + c0 + u) := by
  have h0 := factor_poly_with_u h_half c3 c2 c1 c0 Q3 Q2 q u 0 hu
  simp only [Nat.add_zero] at h0
  exact h0

private theorem factor_quad_with_u (h_half c2 c1 c0 Q2 q u : Nat)
    (hu : Q2 + q = 2 * u) :
    ((2 * h_half) * c2 + h_half) * Q2 + ((2 * h_half) * c1 + h_half) * q + (2 * h_half) * c0 =
    (2 * h_half) * (c2 * Q2 + c1 * q + c0 + u) := by
  have hu' : h_half * (2 * u) = h_half * Q2 + h_half * q := by
    rw [<- hu, Nat.mul_add]
  have hrhs : (2 * h_half) * (c2 * Q2 + c1 * q + c0 + u) =
              ((2 * h_half) * c2) * Q2 + ((2 * h_half) * c1) * q + (2 * h_half) * c0 + h_half * (2 * u) := by
    poly_nat
  rw [hrhs, hu']
  poly_nat

private theorem combine_even_branch (a2 a1 a0 b2 b1 b0 c1 c0 d0 Q3 Q2 q u : Nat)
    (hu : Q2 + q = 2 * u)
    (h2 : 6 * a2 + 1 = b2 + 66)
    (h1 : 6 * a1 + 1 = b1 + 3 * c1 + 10)
    (h0 : 6 * a0 = b0 + 3 * c0 + 2 * d0) :
    6 * (15 * Q3 + a2 * Q2 + a1 * q + a0 + u) =
      (90 * Q3 + b2 * Q2 + b1 * q + b0 + u) + 3 * (22 * Q2 + c1 * q + c0 + u) + 2 * (5 * q + d0) := by
  have h90 : (6 : Nat) * 15 = 90 := rfl
  have h66 : (3 : Nat) * 22 = 66 := rfl
  have h10 : (2 : Nat) * 5 = 10 := rfl
  have h6u : 6 * u = 4 * u + (Q2 + q) := by omega
  have h3u : u + 3 * u = 4 * u := by omega
  calc 6 * (15 * Q3 + a2 * Q2 + a1 * q + a0 + u)
      = 90 * Q3 + (6 * a2) * Q2 + (6 * a1) * q + 6 * a0 + 6 * u := by
          simp only [Nat.mul_add, <- Nat.mul_assoc, h90]
    _ = 90 * Q3 + (6 * a2 + 1) * Q2 + (6 * a1 + 1) * q + 6 * a0 + 4 * u := by
          rw [h6u]; poly_nat
    _ = 90 * Q3 + (b2 + 66) * Q2 + (b1 + 3 * c1 + 10) * q + (b0 + 3 * c0 + 2 * d0) + 4 * u := by
          rw [h2, h1, h0]
    _ = 90 * Q3 + b2 * Q2 + b1 * q + b0 + 66 * Q2 + (3 * c1) * q + 3 * c0 + 10 * q + 2 * d0 + (u + 3 * u) := by
          rw [<- h3u]; poly_nat
    _ = (90 * Q3 + b2 * Q2 + b1 * q + b0 + u) + 3 * (22 * Q2 + c1 * q + c0 + u) + 2 * (5 * q + d0) := by
          simp only [Nat.mul_add, <- Nat.mul_assoc, h66, h10]; poly_nat

private theorem combine_odd_branch (a2 a1 a0 b2 b1 b0 c1 c0 d0 Q3 Q2 q u : Nat)
    (hu : Q2 + q = 2 * u)
    (h2 : 6 * a2 = b2 + 66 + 2)
    (h1 : 6 * a1 = b1 + 3 * c1 + 10 + 2)
    (h0 : 6 * a0 = b0 + 3 * c0 + 2 * d0) :
    6 * (15 * Q3 + a2 * Q2 + a1 * q + a0) =
      (90 * Q3 + b2 * Q2 + b1 * q + b0 + u) + 3 * (22 * Q2 + c1 * q + c0 + u) + 2 * (5 * q + d0) := by
  have h90 : (6 : Nat) * 15 = 90 := rfl
  have h66 : (3 : Nat) * 22 = 66 := rfl
  have h10 : (2 : Nat) * 5 = 10 := rfl
  have h4u : u + 3 * u = 2 * Q2 + 2 * q := by omega
  calc 6 * (15 * Q3 + a2 * Q2 + a1 * q + a0)
      = 90 * Q3 + (6 * a2) * Q2 + (6 * a1) * q + 6 * a0 := by
          simp only [Nat.mul_add, <- Nat.mul_assoc, h90]
    _ = 90 * Q3 + (b2 + 66 + 2) * Q2 + (b1 + 3 * c1 + 10 + 2) * q + (b0 + 3 * c0 + 2 * d0) := by
          rw [h2, h1, h0]
    _ = 90 * Q3 + b2 * Q2 + b1 * q + b0 + 66 * Q2 + (3 * c1) * q + 3 * c0 + 10 * q + 2 * d0 + (2 * Q2 + 2 * q) := by
          poly_nat
    _ = 90 * Q3 + b2 * Q2 + b1 * q + b0 + 66 * Q2 + (3 * c1) * q + 3 * c0 + 10 * q + 2 * d0 + (u + 3 * u) := by
          rw [<- h4u]
    _ = (90 * Q3 + b2 * Q2 + b1 * q + b0 + u) + 3 * (22 * Q2 + c1 * q + c0 + u) + 2 * (5 * q + d0) := by
          simp only [Nat.mul_add, <- Nat.mul_assoc, h66, h10]; poly_nat

theorem s3_weyl_burnside_chamber_theorem (k : Nat) :
    6 * n3Ordered k = n3Unordered k + 3 * cWall k + 2 * cDiag k := by
  unfold n3Ordered n3Unordered cWall cDiag
  let q := k / 6
  have hq : k = 6 * q + k % 6 := (Nat.div_add_mod k 6).symm
  rcases qq_even q with ⟨u, hu⟩
  have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hmod with hr | hr | hr | hr | hr | hr
  · have hk2 : k % 2 = 0 := by omega
    have hc : cDiagOffset 0 = 6 := rfl
    simp only [hk2, ↓reduceIte, hr, hc]
    have hkq : k = 6 * q + 0 := by omega
    rw [hkq, Nat.add_assoc (_ + 324 * _) 240 _, poly_eval_6q 10 102 324 _ q 0,
        poly_eval_6q 10 57 122 99 q 0, quad_eval_6q 5 18 16 q 0]
    have fA := factor_poly_with_u_exact 72 15 25 13 2 (q * q * q) (q * q) q u hu
    have fB := factor_poly_with_u 12 90 85 30 4 (q * q * q) (q * q) q u 3 hu
    have fC := factor_quad_with_u 4 22 13 2 (q * q) q u hu
    have fD : 5 * (6 * q + 0) + 6 = 6 * (5 * q + 1) := by omega
    rw [show (10 * 216) * (q * q * q) + (10 * 108 * 0 + 102 * 36) * (q * q) +
             (10 * 18 * (0 * 0) + 102 * 12 * 0 + 324 * 6) * q +
             (10 * (0 * 0 * 0) + 102 * (0 * 0) + 324 * 0 + (240 + 8 * 6)) = _ from fA,
        show (10 * 216) * (q * q * q) + (10 * 108 * 0 + 57 * 36) * (q * q) +
             (10 * 18 * (0 * 0) + 57 * 12 * 0 + 122 * 6) * q +
             (10 * (0 * 0 * 0) + 57 * (0 * 0) + 122 * 0 + 99) = _ from fB,
        show (5 * 36) * (q * q) + (5 * 12 * 0 + 18 * 6) * q +
             (5 * (0 * 0) + 18 * 0 + 16) = _ from fC,
        fD,
        mul_div_exact 144 _ (by omega), mul_add_div_exact 24 _ 3 (by omega),
        mul_div_exact 8 _ (by omega), mul_div_exact 6 _ (by omega)]
    exact combine_even_branch 25 13 2 85 30 4 13 2 1 (q * q * q) (q * q) q u hu rfl rfl rfl
  · have hne2 : ¬ (k % 2 = 0) := by omega
    have hc : cDiagOffset 1 = 13 := rfl
    simp only [hne2, ↓reduceIte, hr, hc]
    have hkq : k = 6 * q + 1 := by omega
    rw [hkq, Nat.add_assoc (_ + 342 * _) 306 _, poly_eval_6q 10 102 342 _ q 1,
        poly_eval_6q 10 57 122 99 q 1, quad_eval_6q 5 20 23 q 1]
    have fA := factor_poly_no_u 144 15 33 24 6 (q * q * q) (q * q) q
    have fB := factor_poly_with_u_exact 12 90 130 66 12 (q * q * q) (q * q) q u hu
    have fC := factor_quad_with_u 4 22 22 6 (q * q) q u hu
    have fD : 5 * (6 * q + 1) + 13 = 6 * (5 * q + 3) := by omega
    rw [show (10 * 216) * (q * q * q) + (10 * 108 * 1 + 102 * 36) * (q * q) +
             (10 * 18 * (1 * 1) + 102 * 12 * 1 + 342 * 6) * q +
             (10 * (1 * 1 * 1) + 102 * (1 * 1) + 342 * 1 + (306 + 8 * 13)) = _ from fA,
        show (10 * 216) * (q * q * q) + (10 * 108 * 1 + 57 * 36) * (q * q) +
             (10 * 18 * (1 * 1) + 57 * 12 * 1 + 122 * 6) * q +
             (10 * (1 * 1 * 1) + 57 * (1 * 1) + 122 * 1 + 99) = _ from fB,
        show (5 * 36) * (q * q) + (5 * 12 * 1 + 20 * 6) * q +
             (5 * (1 * 1) + 20 * 1 + 23) = _ from fC,
        fD,
        mul_div_exact 144 _ (by omega), mul_div_exact 24 _ (by omega),
        mul_div_exact 8 _ (by omega), mul_div_exact 6 _ (by omega)]
    exact combine_odd_branch 33 24 6 130 66 12 22 6 3 (q * q * q) (q * q) q u hu rfl rfl rfl
  · have hk2 : k % 2 = 0 := by omega
    have hc : cDiagOffset 2 = 8 := rfl
    simp only [hk2, ↓reduceIte, hr, hc]
    have hkq : k = 6 * q + 2 := by omega
    rw [hkq, Nat.add_assoc (_ + 324 * _) 240 _, poly_eval_6q 10 102 324 _ q 2,
        poly_eval_6q 10 57 122 99 q 2, quad_eval_6q 5 18 16 q 2]
    have fA := factor_poly_with_u_exact 72 15 40 35 10 (q * q * q) (q * q) q u hu
    have fB := factor_poly_with_u 12 90 175 117 27 (q * q * q) (q * q) q u 3 hu
    have fC := factor_quad_with_u 4 22 28 9 (q * q) q u hu
    have fD : 5 * (6 * q + 2) + 8 = 6 * (5 * q + 3) := by omega
    rw [show (10 * 216) * (q * q * q) + (10 * 108 * 2 + 102 * 36) * (q * q) +
             (10 * 18 * (2 * 2) + 102 * 12 * 2 + 324 * 6) * q +
             (10 * (2 * 2 * 2) + 102 * (2 * 2) + 324 * 2 + (240 + 8 * 8)) = _ from fA,
        show (10 * 216) * (q * q * q) + (10 * 108 * 2 + 57 * 36) * (q * q) +
             (10 * 18 * (2 * 2) + 57 * 12 * 2 + 122 * 6) * q +
             (10 * (2 * 2 * 2) + 57 * (2 * 2) + 122 * 2 + 99) = _ from fB,
        show (5 * 36) * (q * q) + (5 * 12 * 2 + 18 * 6) * q +
             (5 * (2 * 2) + 18 * 2 + 16) = _ from fC,
        fD,
        mul_div_exact 144 _ (by omega), mul_add_div_exact 24 _ 3 (by omega),
        mul_div_exact 8 _ (by omega), mul_div_exact 6 _ (by omega)]
    exact combine_even_branch 40 35 10 175 117 27 28 9 3 (q * q * q) (q * q) q u hu rfl rfl rfl
  · have hne2 : ¬ (k % 2 = 0) := by omega
    have hc : cDiagOffset 3 = 9 := rfl
    simp only [hne2, ↓reduceIte, hr, hc]
    have hkq : k = 6 * q + 3 := by omega
    rw [hkq, Nat.add_assoc (_ + 342 * _) 306 _, poly_eval_6q 10 102 342 _ q 3,
        poly_eval_6q 10 57 122 99 q 3, quad_eval_6q 5 20 23 q 3]
    have fA := factor_poly_no_u 144 15 48 51 18 (q * q * q) (q * q) q
    have fB := factor_poly_with_u_exact 12 90 220 183 52 (q * q * q) (q * q) q u hu
    have fC := factor_quad_with_u 4 22 37 16 (q * q) q u hu
    have fD : 5 * (6 * q + 3) + 9 = 6 * (5 * q + 4) := by omega
    rw [show (10 * 216) * (q * q * q) + (10 * 108 * 3 + 102 * 36) * (q * q) +
             (10 * 18 * (3 * 3) + 102 * 12 * 3 + 342 * 6) * q +
             (10 * (3 * 3 * 3) + 102 * (3 * 3) + 342 * 3 + (306 + 8 * 9)) = _ from fA,
        show (10 * 216) * (q * q * q) + (10 * 108 * 3 + 57 * 36) * (q * q) +
             (10 * 18 * (3 * 3) + 57 * 12 * 3 + 122 * 6) * q +
             (10 * (3 * 3 * 3) + 57 * (3 * 3) + 122 * 3 + 99) = _ from fB,
        show (5 * 36) * (q * q) + (5 * 12 * 3 + 20 * 6) * q +
             (5 * (3 * 3) + 20 * 3 + 23) = _ from fC,
        fD,
        mul_div_exact 144 _ (by omega), mul_div_exact 24 _ (by omega),
        mul_div_exact 8 _ (by omega), mul_div_exact 6 _ (by omega)]
    exact combine_odd_branch 48 51 18 220 183 52 37 16 4 (q * q * q) (q * q) q u hu rfl rfl rfl
  · have hk2 : k % 2 = 0 := by omega
    have hc : cDiagOffset 4 = 10 := rfl
    simp only [hk2, ↓reduceIte, hr, hc]
    have hkq : k = 6 * q + 4 := by omega
    rw [hkq, Nat.add_assoc (_ + 324 * _) 240 _, poly_eval_6q 10 102 324 _ q 4,
        poly_eval_6q 10 57 122 99 q 4, quad_eval_6q 5 18 16 q 4]
    have fA := factor_poly_with_u_exact 72 15 55 67 27 (q * q * q) (q * q) q u hu
    have fB := factor_poly_with_u 12 90 265 264 89 (q * q * q) (q * q) q u 3 hu
    have fC := factor_quad_with_u 4 22 43 21 (q * q) q u hu
    have fD : 5 * (6 * q + 4) + 10 = 6 * (5 * q + 5) := by omega
    rw [show (10 * 216) * (q * q * q) + (10 * 108 * 4 + 102 * 36) * (q * q) +
             (10 * 18 * (4 * 4) + 102 * 12 * 4 + 324 * 6) * q +
             (10 * (4 * 4 * 4) + 102 * (4 * 4) + 324 * 4 + (240 + 8 * 10)) = _ from fA,
        show (10 * 216) * (q * q * q) + (10 * 108 * 4 + 57 * 36) * (q * q) +
             (10 * 18 * (4 * 4) + 57 * 12 * 4 + 122 * 6) * q +
             (10 * (4 * 4 * 4) + 57 * (4 * 4) + 122 * 4 + 99) = _ from fB,
        show (5 * 36) * (q * q) + (5 * 12 * 4 + 18 * 6) * q +
             (5 * (4 * 4) + 18 * 4 + 16) = _ from fC,
        fD,
        mul_div_exact 144 _ (by omega), mul_add_div_exact 24 _ 3 (by omega),
        mul_div_exact 8 _ (by omega), mul_div_exact 6 _ (by omega)]
    exact combine_even_branch 55 67 27 265 264 89 43 21 5 (q * q * q) (q * q) q u hu rfl rfl rfl
  · have hne2 : ¬ (k % 2 = 0) := by omega
    have hc : cDiagOffset 5 = 11 := rfl
    simp only [hne2, ↓reduceIte, hr, hc]
    have hkq : k = 6 * q + 5 := by omega
    rw [hkq, Nat.add_assoc (_ + 342 * _) 306 _, poly_eval_6q 10 102 342 _ q 5,
        poly_eval_6q 10 57 122 99 q 5, quad_eval_6q 5 20 23 q 5]
    have fA := factor_poly_no_u 144 15 63 88 41 (q * q * q) (q * q) q
    have fB := factor_poly_with_u_exact 12 90 310 360 141 (q * q * q) (q * q) q u hu
    have fC := factor_quad_with_u 4 22 52 31 (q * q) q u hu
    have fD : 5 * (6 * q + 5) + 11 = 6 * (5 * q + 6) := by omega
    rw [show (10 * 216) * (q * q * q) + (10 * 108 * 5 + 102 * 36) * (q * q) +
             (10 * 18 * (5 * 5) + 102 * 12 * 5 + 342 * 6) * q +
             (10 * (5 * 5 * 5) + 102 * (5 * 5) + 342 * 5 + (306 + 8 * 11)) = _ from fA,
        show (10 * 216) * (q * q * q) + (10 * 108 * 5 + 57 * 36) * (q * q) +
             (10 * 18 * (5 * 5) + 57 * 12 * 5 + 122 * 6) * q +
             (10 * (5 * 5 * 5) + 57 * (5 * 5) + 122 * 5 + 99) = _ from fB,
        show (5 * 36) * (q * q) + (5 * 12 * 5 + 20 * 6) * q +
             (5 * (5 * 5) + 20 * 5 + 23) = _ from fC,
        fD,
        mul_div_exact 144 _ (by omega), mul_div_exact 24 _ (by omega),
        mul_div_exact 8 _ (by omega), mul_div_exact 6 _ (by omega)]
    exact combine_odd_branch 63 88 41 310 360 141 52 31 6 (q * q * q) (q * q) q u hu rfl rfl rfl

theorem n3_step6_even_closed_form (q : Nat) :
    n3Unordered (6 * q) = 90 * (q * q * q) + 85 * (q * q) + 30 * q + 4 + (q * q + q) / 2 := by
  unfold n3Unordered
  rcases qq_even q with ⟨u, hu⟩
  have h0 : 6 * q = 6 * q + 0 := by omega
  rw [h0, poly_eval_6q 10 57 122 99 q 0, hu, mul_div_exact 2 u (by omega)]
  have fB := factor_poly_with_u 12 90 85 30 4 (q * q * q) (q * q) q u 3 hu
  rw [show (10 * 216) * (q * q * q) + (10 * 108 * 0 + 57 * 36) * (q * q) +
           (10 * 18 * (0 * 0) + 57 * 12 * 0 + 122 * 6) * q +
           (10 * (0 * 0 * 0) + 57 * (0 * 0) + 122 * 0 + 99) = _ from fB,
      mul_add_div_exact 24 _ 3 (by omega)]

theorem n3_step6_odd_closed_form (q : Nat) :
    n3Unordered (6 * q + 1) = 90 * (q * q * q) + 130 * (q * q) + 66 * q + 12 + (q * q + q) / 2 := by
  unfold n3Unordered
  rcases qq_even q with ⟨u, hu⟩
  rw [poly_eval_6q 10 57 122 99 q 1, hu, mul_div_exact 2 u (by omega)]
  have fB := factor_poly_with_u_exact 12 90 130 66 12 (q * q * q) (q * q) q u hu
  rw [show (10 * 216) * (q * q * q) + (10 * 108 * 1 + 57 * 36) * (q * q) +
           (10 * 18 * (1 * 1) + 57 * 12 * 1 + 122 * 6) * q +
           (10 * (1 * 1 * 1) + 57 * (1 * 1) + 122 * 1 + 99) = _ from fB,
      mul_div_exact 24 _ (by omega)]

theorem n3Unordered_initial_16 :
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].map n3Unordered =
      [4, 12, 27, 52, 89, 141, 210, 299, 410, 546, 709, 902, 1127, 1387, 1684, 2021] := rfl

theorem n3Ordered_initial_16 :
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].map n3Ordered =
      [2, 6, 10, 18, 27, 41, 56, 78, 101, 132, 165, 207, 251, 306, 363, 432] := rfl

theorem cWall_initial_16 :
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].map cWall =
      [2, 6, 9, 16, 21, 31, 38, 51, 60, 76, 87, 106, 119, 141, 156, 181] := rfl

theorem noisy_auditor_puw_bias_and_rogan_gladen (d_scale err_aud puw p_unan : Int) :
    (((d_scale - 2 * err_aud) * puw + err_aud * p_unan) - d_scale * puw =
      err_aud * (p_unan - 2 * puw)) ∧
    (((d_scale - 2 * err_aud) * puw + err_aud * p_unan) - err_aud * p_unan =
      (d_scale - 2 * err_aud) * puw) := by
  have hL : (d_scale - 2 * err_aud) * puw = d_scale * puw - (2 * err_aud) * puw :=
    Int.sub_mul d_scale (2 * err_aud) puw
  have hR : err_aud * (p_unan - 2 * puw) = err_aud * p_unan - err_aud * (2 * puw) :=
    Int.mul_sub err_aud p_unan (2 * puw)
  have hM : (2 * err_aud) * puw = err_aud * (2 * puw) := by
    rw [Int.mul_comm 2 err_aud, Int.mul_assoc err_aud 2 puw]
  rw [hL, hR, hM]
  omega

theorem noisy_auditor_puw_strict_positive_bias (d_scale err_aud puw p_unan : Int)
    (herr : 0 < err_aud) (hunan : 2 * puw < p_unan) :
    d_scale * puw < (d_scale - 2 * err_aud) * puw + err_aud * p_unan := by
  have hbias := (noisy_auditor_puw_bias_and_rogan_gladen d_scale err_aud puw p_unan).1
  have hpos : 0 < err_aud * (p_unan - 2 * puw) := Int.mul_pos herr (by omega)
  omega

theorem noisy_auditor_spurious_covariance_centered (c_true d_scale err_aud delta0 delta1 : Int) :
    (4 * c_true + 2 * d_scale * (d_scale - 2 * err_aud) * (delta0 + delta1) +
      d_scale * d_scale * d_scale * d_scale +
      d_scale * d_scale * (delta0 * delta1)) -
    ((d_scale - 2 * err_aud) * (d_scale - 2 * err_aud) * (delta0 * delta1) +
      2 * d_scale * (d_scale - 2 * err_aud) * (delta0 + delta1) +
      d_scale * d_scale * d_scale * d_scale) =
    4 * c_true + 4 * err_aud * (d_scale - err_aud) * (delta0 * delta1) := by
  have hdiff : d_scale * d_scale - (d_scale - 2 * err_aud) * (d_scale - 2 * err_aud) =
               4 * err_aud * (d_scale - err_aud) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : d_scale * (2 * err_aud) = 2 * (d_scale * err_aud) := by
      rw [<- Int.mul_assoc, Int.mul_comm d_scale 2, Int.mul_assoc]
    have e2 : (2 * err_aud) * d_scale = 2 * (d_scale * err_aud) := by
      rw [Int.mul_assoc, Int.mul_comm err_aud d_scale]
    have e3 : (2 * err_aud) * (2 * err_aud) = 4 * (err_aud * err_aud) := by
      have h22 : (2 : Int) * 2 = 4 := rfl
      calc (2 * err_aud) * (2 * err_aud)
          = 2 * (err_aud * (2 * err_aud)) := Int.mul_assoc 2 err_aud (2 * err_aud)
        _ = 2 * ((err_aud * 2) * err_aud) := by rw [<- Int.mul_assoc err_aud 2 err_aud]
        _ = 2 * ((2 * err_aud) * err_aud) := by rw [Int.mul_comm err_aud 2]
        _ = 2 * (2 * (err_aud * err_aud)) := by rw [Int.mul_assoc 2 err_aud err_aud]
        _ = ((2 : Int) * 2) * (err_aud * err_aud) := (Int.mul_assoc 2 2 (err_aud * err_aud)).symm
        _ = 4 * (err_aud * err_aud) := by rw [h22]
    have e4 : 4 * err_aud * (d_scale - err_aud) = 4 * (d_scale * err_aud) - 4 * (err_aud * err_aud) := by
      rw [Int.mul_sub, Int.mul_assoc, Int.mul_comm err_aud d_scale, Int.mul_assoc]
    rw [e1, e2, e3, e4]
    omega
  have hprod : (d_scale * d_scale) * (delta0 * delta1) -
                 ((d_scale - 2 * err_aud) * (d_scale - 2 * err_aud)) * (delta0 * delta1) =
               (4 * err_aud * (d_scale - err_aud)) * (delta0 * delta1) := by
    rw [<- Int.sub_mul, hdiff]
  omega

theorem noisy_auditor_spurious_covariance_strict_pos (d_scale err_aud delta0 delta1 : Int)
    (he0 : 0 < err_aud) (he1 : err_aud < d_scale)
    (hd0 : 0 < delta0) (hd1 : 0 < delta1) :
    0 < 4 * err_aud * (d_scale - err_aud) * (delta0 * delta1) := by
  have h1 : 0 < 4 * err_aud := by omega
  have h2 : 0 < (4 * err_aud) * (d_scale - err_aud) := Int.mul_pos h1 (by omega)
  have h3 : 0 < delta0 * delta1 := Int.mul_pos hd0 hd1
  exact Int.mul_pos h2 h3

def bayesFusedAcc (d_scale r_c err_aud : Int) : Int :=
  if r_c <= err_aud then d_scale - r_c else d_scale - err_aud

def blindAuditAcc (d_scale err_aud : Int) : Int := d_scale - err_aud

theorem bayes_fused_audit_strict_dominance (d_scale r_c err_aud : Int) :
    (blindAuditAcc d_scale err_aud <= bayesFusedAcc d_scale r_c err_aud ∧
      d_scale - r_c <= bayesFusedAcc d_scale r_c err_aud) ∧
    (r_c < err_aud -> blindAuditAcc d_scale err_aud < bayesFusedAcc d_scale r_c err_aud) := by
  unfold bayesFusedAcc blindAuditAcc
  have hcases : r_c <= err_aud ∨ ¬ (r_c <= err_aud) := by omega
  cases hcases with
  | inl hle =>
    simp only [hle, ↓reduceIte]
    omega
  | inr hgt =>
    simp only [hgt, ↓reduceIte]
    omega

end Konu12Dalga15
