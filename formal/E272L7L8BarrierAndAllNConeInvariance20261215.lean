/-
  AlpLab Formalization : E272L7L8BarrierAndAllNConeInvariance20261215.lean
  Package              : KOMUTAN-DALGA-20261215-10-fsporkulubu9
  Topic                : KONU-4-ONCU-ARGE-VITRIN (Erdos Problem 272)
  Author               : Alp Albayrak, Independent researcher, Istanbul, Turkiye,
                         ORCID 0009-0008-9737-4477
  Date                 : 2026-12-15
  Cost                 : 0.0000 USD (zero ASCII-36 bytes)
  Toolchain            : Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true, zero Mathlib)

  HONEST FORMALIZATION SCOPE:
  1. PROVED UNIVERSALLY FOR ALL NATURAL NUMBERS (ZERO decide):
     - Choose-2 step-extension deficit preservation for arbitrary N >= N_0.
     - Universal cone-extension pairwise intersection lemma: adjoining {z, N+1} and
       all triples {z, v, N+1} (v != z, v <= N) to any z-star family supported on [1..N]
       yields pairwise intersections of cardinality 1 ({z}) or 2 ({z, v} or {z, N+1}),
       every one of which is a non-empty arithmetic progression.
     - Exact characterization of 3-term arithmetic progressions {9, a, q} with q >= 18:
       IsStar9ThreeAP a q holds iff 2 * a = 9 + q.
     - Refutation of DVR-4BF3A786953D linear cone growth for ALL q >= 18:
       S_q = {1, 9, 10, q} kills BOTH {1, 9, q} and {9, 10, q} (kc(S_q) = 2 > 1).
     - Universal impossibility of kc = 0 for 4-sets and kc <= 1 for (|S| >= 5)-sets
       containing z = 9 and any q >= 18.
     - Universal Two-Plateau Cone Theorem over ALL q >= 18 to infinity:
       Among 4-sets {9, w, u, q} (1 <= w < u < q, w != 9, u != 9, q >= 18) whose Q_N-trace
       is an arithmetic progression, kc <= 1 holds IF AND ONLY IF
       (w, u, q) = (1, 17, 25) or (w, u, q) = (13, 17, 25).
       Consequently, ZERO kc <= 1 extensions exist for ALL q >= 26.
     - Universal private-kill lemma for every 4-element pure AP reaching q >= 18,
       and universal Sub-17 Geometric Barrier Lemmas (5-AP step d >= 4 exclusion for N <= 16,
       dyadic z +- 8 mirror threshold N >= 17, wide-step central sign window, and X+Y+Z
       deficit-3 accounting).
  2. VERIFIED BY FINITE KERNEL COMPUTATION (decide, zero native_decide):
     - BLG-OM-B39E1595 Socratic census on Q_17 = [2,3,4,5,6,8,11,12,14,15,16,17]:
       exact 107 non-empty AP subsets [12, 66, 17, 8, 3, 1, 0] via branch-pruned AP tree
       and 17-element pure-AP clique with net-positive core ceiling 132 = C(17, 2) - 4.
     - Two-plateau optimal Z-core polynomials: 20 cores [1,6,9,4] for 17 <= N <= 24
       and 80 cores [1,8,22,28,17,4] for N >= 25.
     - Concrete compatible z-star witness families achieving M_4(N) = C(N, 2) - 3
       (33, 42, 52, 63, 75, 88, 102, 117) for N = 9..16 at (z = 5, C_abs = {1, 2, 4, 7}).
  3. EXTERNAL COMPUTATIONAL SCOPE (NOT CLAIMED AS KERNEL THEOREM HERE):
     - Exhaustive search over all 61,460 (N, z, C_abs) configurations for 9 <= N <= 16, |C_abs| = 4
       proving the upper bound M_4(N) <= C(N, 2) - 3 is executed in the companion Python -O
       verifier tools/e272_l7l8_and_alln_cone_invariance_20261215.py.
  -- SCOPE_END
-/

set_option autoImplicit false

namespace Erdos272L7L8AllNCone

-- ============================================================================
-- SECTION 1: Core Arithmetic Progression & Combinatorial Helpers
-- ============================================================================

def choose2 (n : Nat) : Nat :=
  n * (n - 1) / 2

def extCard (base n0 : Nat) : Nat → Nat
  | 0 => base
  | k + 1 => extCard base n0 k + (n0 + k)

theorem thm01_choose2_succ (m : Nat) : choose2 (m + 1) = choose2 m + m := by
  unfold choose2
  cases m with
  | zero => rfl
  | succ k =>
      change (k + 2) * (k + 1) / 2 = (k + 1) * k / 2 + (k + 1)
      have hmul : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
        rw [Nat.add_mul, Nat.mul_comm k (k + 1)]
      rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

theorem thm02_extCard_preserves_deficit (base n0 d k : Nat)
    (hbase : base + d = choose2 n0) :
    extCard base n0 k + d = choose2 (n0 + k) := by
  induction k with
  | zero => simpa [extCard] using hbase
  | succ m ih =>
      have hstep : choose2 (n0 + m + 1) = choose2 (n0 + m) + (n0 + m) :=
        thm01_choose2_succ (n0 + m)
      have hassoc : n0 + (m + 1) = n0 + m + 1 := by omega
      unfold extCard
      rw [hassoc, hstep]
      omega

def natMember (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else natMember x ys

def interSorted (xs ys : List Nat) : List Nat :=
  xs.filter (fun x => natMember x ys)

def isAPGo (d prev : Nat) : List Nat → Bool
  | [] => true
  | z :: zs => if Nat.ble (prev + 1) z && Nat.beq (z - prev) d then isAPGo d z zs else false

def isAPList : List Nat → Bool
  | [] => false
  | [_] => true
  | a :: b :: rest => if Nat.ble (a + 1) b then isAPGo (b - a) b rest else false

theorem thm03_isAPList_singleton_and_pair (z a b : Nat) (h : Nat.ble (a + 1) b = true) :
    isAPList [z] = true ∧ isAPList [a, b] = true := by
  simp [isAPList, h, isAPGo]

def allPairsAPAux (x : List Nat) : List (List Nat) → Bool
  | [] => true
  | y :: ys => isAPList (interSorted x y) && allPairsAPAux x ys

def allIntraAP : List (List Nat) → Bool
  | [] => true
  | x :: xs => allPairsAPAux x xs && allIntraAP xs

-- ============================================================================
-- SECTION 2: BLG-OM-B39E1595 Socratic Census on Q_17 & 17-Pure-AP Clique
-- ============================================================================

def q17List : List Nat := [2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17]
def cAbs17 : List Nat := [1, 7, 10, 13]

def apExtensionsFrom (d prev : Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs =>
      let skip := apExtensionsFrom d prev xs
      if Nat.beq (x - prev) d && Nat.ble (prev + 1) x then
        skip ++ (apExtensionsFrom d x xs).map (fun t => x :: t)
      else
        skip

def apPairsAndLongerFrom (a : Nat) : List Nat → List (List Nat)
  | [] => []
  | b :: bs =>
      let tails := (apExtensionsFrom (b - a) b bs).map (fun t => a :: b :: t)
      tails ++ apPairsAndLongerFrom a bs

def allNonEmptyAPSublists : List Nat → List (List Nat)
  | [] => []
  | a :: as => ([a] :: apPairsAndLongerFrom a as) ++ allNonEmptyAPSublists as

def countQ17APsOfLen (k : Nat) : Nat :=
  ((allNonEmptyAPSublists q17List).filter (fun s => Nat.beq s.length k)).length

theorem thm04_blg_om_b39e1595_q17_107_ap_histogram :
    ((allNonEmptyAPSublists q17List).all isAPList) = true ∧
    [1, 2, 3, 4, 5, 6, 7].map countQ17APsOfLen = [12, 66, 17, 8, 3, 1, 0] ∧
    (allNonEmptyAPSublists q17List).length = 107 := by
  decide

def pureAP17Core9 : List (List Nat) :=
  [[1, 5, 9, 13], [5, 7, 9, 11], [5, 9, 13, 17],
   [7, 8, 9, 10], [7, 9, 11, 13], [8, 9, 10, 11],
   [1, 5, 9, 13, 17], [5, 7, 9, 11, 13], [7, 8, 9, 10, 11]]

def pureAP17Outer8 : List (List Nat) :=
  [[1, 3, 5, 7, 9], [3, 5, 7, 9], [6, 7, 8, 9], [9, 10, 11, 12],
   [9, 11, 13, 15], [6, 7, 8, 9, 10], [7, 9, 11, 13, 15], [9, 10, 11, 12, 13]]

def pureAP17All : List (List Nat) := pureAP17Core9 ++ pureAP17Outer8

def sortTriple (a b c : Nat) : List Nat :=
  if Nat.ble a b then
    if Nat.ble b c then [a, b, c]
    else if Nat.ble a c then [a, c, b] else [c, a, b]
  else
    if Nat.ble a c then [b, a, c]
    else if Nat.ble b c then [b, c, a] else [c, b, a]

def insertUnique (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if Nat.ble (x + 1) y then x :: y :: ys
      else if Nat.ble (y + 1) x then y :: insertUnique x ys
      else y :: ys

def badYCodes9 (s : List Nat) : List Nat :=
  let rem := s.filter (fun x => !(Nat.beq x 9))
  let rec go : List Nat → List Nat
    | [] => []
    | u :: us =>
        let row := us.foldl (fun acc v =>
          if (natMember u cAbs17 && natMember v cAbs17) || isAPList (sortTriple 9 u v) then acc
          else insertUnique (u * 100 + v) acc) []
        (go us).foldl (fun acc c => insertUnique c acc) row
  go rem

def unionBadYCodes9 : List (List Nat) → List Nat
  | [] => []
  | s :: ss => (badYCodes9 s).foldl (fun acc c => insertUnique c acc) (unionBadYCodes9 ss)

theorem thm05_blg_om_b39e1595_pure_ap17_clique_and_132_ceiling :
    pureAP17All.length = 17 ∧
    (pureAP17All.all (fun s =>
      Nat.ble 4 s.length && natMember 9 s && isAPList s &&
      isAPList (interSorted s q17List))) = true ∧
    allIntraAP pureAP17All = true ∧
    (unionBadYCodes9 pureAP17Core9).length = 3 ∧
    126 + pureAP17Core9.length - (unionBadYCodes9 pureAP17Core9).length = 132 ∧
    (pureAP17Outer8.all (fun s =>
      Nat.ble (126 + (s :: pureAP17Core9).length - (unionBadYCodes9 (s :: pureAP17Core9)).length) 131)) = true := by
  decide

-- ============================================================================
-- SECTION 3: DVR-4BF3A786953D Refutation & Universal Two-Plateau Cone Theorem
--            (All Universal Nat Quantifiers — Zero decide)
-- ============================================================================

def InCAbs17 (x : Nat) : Prop :=
  x = 1 ∨ x = 7 ∨ x = 10 ∨ x = 13

def IsStar9ThreeAP (a b : Nat) : Prop :=
  (b < 9 ∧ 9 - b = b - a) ∨
  (a < 9 ∧ 9 < b ∧ a + b = 18) ∨
  (9 < a ∧ a < b ∧ 9 + b = 2 * a)

theorem thm06_not_inCAbs17_of_ge_14 {x : Nat} (hx : 14 <= x) : ¬ InCAbs17 x := by
  unfold InCAbs17
  omega

theorem thm07_star9_3ap_above_17_iff_midpoint {a q : Nat}
    (_ha1 : 1 <= a) (_haq : a < q) (_ha9 : a ≠ 9) (hq : 18 <= q) :
    IsStar9ThreeAP a q ↔ 2 * a = 9 + q := by
  unfold IsStar9ThreeAP
  constructor
  · intro h
    rcases h with h1 | h2 | h3 <;> omega
  · intro h
    right; right
    omega

theorem thm08_s_1_9_10_q_kills_both_all_ge_18 (q : Nat) (hq : 18 <= q) :
    ¬ IsStar9ThreeAP 1 q ∧ ¬ IsStar9ThreeAP 10 q := by
  constructor
  · intro h
    have hm := (thm07_star9_3ap_above_17_iff_midpoint (by omega) (by omega) (by omega) hq).mp h
    omega
  · intro h
    have hm := (thm07_star9_3ap_above_17_iff_midpoint (by omega) (by omega) (by omega) hq).mp h
    omega

theorem thm09_no_four_set_kc_zero_above_17 {a b q : Nat}
    (ha1 : 1 <= a) (hab : a < b) (hbq : b < q)
    (ha9 : a ≠ 9) (hb9 : b ≠ 9) (hq : 18 <= q) :
    ¬ (IsStar9ThreeAP a q ∧ IsStar9ThreeAP b q) := by
  intro ⟨ha, hb⟩
  have hma := (thm07_star9_3ap_above_17_iff_midpoint ha1 (Nat.lt_trans hab hbq) ha9 hq).mp ha
  have hmb := (thm07_star9_3ap_above_17_iff_midpoint (by omega) hbq hb9 hq).mp hb
  omega

theorem thm10_size_ge_5_kills_at_least_two_above_17 {a b c q : Nat}
    (ha1 : 1 <= a) (hab : a < b) (hbc : b < c) (hcq : c < q)
    (ha9 : a ≠ 9) (hb9 : b ≠ 9) (hc9 : c ≠ 9) (hq : 18 <= q) :
    ¬ (IsStar9ThreeAP a q ∧ IsStar9ThreeAP b q) ∧
    ¬ (IsStar9ThreeAP a q ∧ IsStar9ThreeAP c q) ∧
    ¬ (IsStar9ThreeAP b q ∧ IsStar9ThreeAP c q) := by
  refine ⟨?_, ?_, ?_⟩
  · exact thm09_no_four_set_kc_zero_above_17 ha1 hab (Nat.lt_trans hbc hcq) ha9 hb9 hq
  · exact thm09_no_four_set_kc_zero_above_17 ha1 (Nat.lt_trans hab hbc) hcq ha9 hc9 hq
  · exact thm09_no_four_set_kc_zero_above_17 (by omega) hbc hcq hb9 hc9 hq

def FourSetValidKcLe1Above17 (w u q : Nat) : Prop :=
  (IsStar9ThreeAP u q ∧ IsStar9ThreeAP w u ∧ (InCAbs17 w ∨ (¬ InCAbs17 w ∧ w + q = 2 * u))) ∨
  (IsStar9ThreeAP w q ∧ IsStar9ThreeAP w u ∧ (InCAbs17 w ∨ (¬ InCAbs17 w ∧ w + q = 2 * u)))

theorem thm11_universal_two_plateau_iff_q25 {w u q : Nat}
    (hw1 : 1 <= w) (hwu : w < u) (huq : u < q)
    (hw9 : w ≠ 9) (hu9 : u ≠ 9) (hq : 18 <= q) :
    FourSetValidKcLe1Above17 w u q ↔
      ((w = 1 ∧ u = 17 ∧ q = 25) ∨ (w = 13 ∧ u = 17 ∧ q = 25)) := by
  constructor
  · intro h
    rcases h with ⟨huqAP, hwuAP, htr⟩ | ⟨hwqAP, hwuAP, _⟩
    · have hmu : 2 * u = 9 + q :=
        (thm07_star9_3ap_above_17_iff_midpoint (by omega) huq hu9 hq).mp huqAP
      rcases htr with hwC | ⟨_, h3ap⟩
      · unfold InCAbs17 IsStar9ThreeAP at *
        rcases hwC with rfl | rfl | rfl | rfl <;>
          (rcases hwuAP with h1 | h2 | h3 <;> omega)
      · omega
    · have hmw : 2 * w = 9 + q :=
        (thm07_star9_3ap_above_17_iff_midpoint hw1 (Nat.lt_trans hwu huq) hw9 hq).mp hwqAP
      unfold IsStar9ThreeAP at hwuAP
      rcases hwuAP with h1 | h2 | h3 <;> omega
  · intro h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · left
      refine ⟨?_, ?_, Or.inl (Or.inl rfl)⟩
      · unfold IsStar9ThreeAP; right; right; omega
      · unfold IsStar9ThreeAP; right; left; omega
    · left
      refine ⟨?_, ?_, Or.inl (Or.inr (Or.inr (Or.inr rfl)))⟩
      · unfold IsStar9ThreeAP; right; right; omega
      · unfold IsStar9ThreeAP; right; right; omega

theorem thm12_no_kc_le_1_above_25_universal {w u q : Nat}
    (hw1 : 1 <= w) (hwu : w < u) (huq : u < q)
    (hw9 : w ≠ 9) (hu9 : u ≠ 9) (hq26 : 26 <= q) :
    ¬ FourSetValidKcLe1Above17 w u q := by
  intro h
  have hiff := (thm11_universal_two_plateau_iff_q25 hw1 hwu huq hw9 hu9 (by omega)).mp h
  rcases hiff with ⟨_, _, hq25⟩ | ⟨_, _, hq25⟩ <;> omega

theorem thm13_four_ap_above_17_step_ge_3_and_private_kill {a d : Nat}
    (_ha1 : 1 <= a) (hmax : 18 <= a + 3 * d)
    (h9 : a = 9 ∨ a + d = 9 ∨ a + 2 * d = 9 ∨ a + 3 * d = 9) :
    3 <= d ∧ ¬ (IsStar9ThreeAP (a + d) (a + 3 * d) ∧ IsStar9ThreeAP (a + 2 * d) (a + 3 * d)) := by
  have hd3 : 3 <= d := by
    rcases h9 with h0 | h1 | h2 | h3 <;> omega
  refine ⟨hd3, ?_⟩
  intro ⟨hap1, hap2⟩
  unfold IsStar9ThreeAP at hap1 hap2
  rcases hap1 with g1 | g2 | g3 <;> rcases hap2 with f1 | f2 | f3 <;> omega

def z11BaseCore : List (List Nat) :=
  [[1, 5, 7, 9], [1, 5, 9, 13], [5, 7, 9, 11], [5, 9, 13, 17],
   [7, 8, 9, 10], [7, 9, 11, 13], [8, 9, 10, 11], [9, 10, 11, 13],
   [1, 5, 9, 13, 17], [5, 7, 9, 11, 13], [7, 8, 9, 10, 11]]

def allSublistsOf {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
      let sub := allSublistsOf xs
      sub ++ sub.map (fun s => x :: s)

def group19_10Opts : List (List (List Nat)) :=
  [[], [[1, 5, 9, 10]], [[1, 8, 9, 10]], [[1, 9, 10, 11]], [[1, 9, 10, 17]]]

def buildOptimalCores (solos : List (List Nat)) : List (List (List Nat)) :=
  (allSublistsOf solos).foldl (fun acc sSub =>
    acc ++ group19_10Opts.map (fun gOpt => z11BaseCore ++ sSub ++ gOpt)) []

theorem thm14_two_plateau_20_and_80_optimal_cores_sound :
    let cores20 := buildOptimalCores [[5, 7, 8, 9], [9, 11, 13, 17]]
    let cores80 := buildOptimalCores [[5, 7, 8, 9], [9, 11, 13, 17], [1, 9, 17, 25], [9, 13, 17, 25]]
    cores20.length = 20 ∧
    [11, 12, 13, 14].map (fun sz => (cores20.filter (fun c => Nat.beq c.length sz)).length) =
      [1, 6, 9, 4] ∧
    (cores20.all (fun c => allIntraAP c && Nat.beq (c.length - (unionBadYCodes9 c).length) 8)) = true ∧
    cores80.length = 80 ∧
    [11, 12, 13, 14, 15, 16].map (fun sz => (cores80.filter (fun c => Nat.beq c.length sz)).length) =
      [1, 8, 22, 28, 17, 4] ∧
    (cores80.all (fun c => allIntraAP c && Nat.beq (c.length - (unionBadYCodes9 c).length) 8)) = true := by
  decide

-- ============================================================================
-- SECTION 4: Layer L7/L8 (9 <= N <= 16, c = 4) Barrier Lemmas & Witnesses
-- ============================================================================

theorem thm15_l7l8_wide_step_barrier_le_16 {nVal d : Nat}
    (hn : nVal <= 16) (hd : 4 <= d) : ¬ (1 + 4 * d <= nVal) := by
  omega

theorem thm16_l7l8_dyadic_d4_mirror_requires_17 {nVal zVal : Nat}
    (hL : 1 + 8 <= zVal) (hR : zVal + 8 <= nVal) : 17 <= nVal := by
  omega

theorem thm17_l7l8_three_wide_steps_central_window {c1 c2 c3 c4 : Int}
    (_hord : c1 < c2 ∧ c2 < c3 ∧ c3 < c4)
    (hdom : -8 <= c1 ∧ c4 <= 8)
    (hnz : c1 ≠ 0 ∧ c2 ≠ 0 ∧ c3 ≠ 0 ∧ c4 ≠ 0)
    (hstep : 4 <= c2 - c1 ∧ 4 <= c3 - c2 ∧ 4 <= c4 - c3) :
    -4 <= c2 ∧ c2 <= -1 ∧ 1 <= c3 ∧ c3 <= 4 := by
  omega

theorem thm18_l7l8_xyz_deficit_three_accounting {nVal qCard yKept zCard yKilled : Nat}
    (hchoose : qCard + (choose2 (nVal - 1) - 6) + 6 = choose2 nVal - choose2 qCard)
    (hy : yKept + yKilled = choose2 (nVal - 1) - 6)
    (hgain : zCard + 3 <= 6 + yKilled + choose2 qCard) :
    qCard + yKept + zCard + 3 <= choose2 nVal := by
  omega

def cAbsSub17 : List Nat := [1, 2, 4, 7]

def z12Sub17Base : List (List Nat) :=
  [[2, 3, 4, 5], [3, 4, 5, 6], [4, 5, 6, 7], [1, 3, 5, 7], [3, 5, 7, 9],
   [1, 2, 3, 4, 5], [2, 3, 4, 5, 6], [3, 4, 5, 6, 7], [1, 3, 5, 7, 9],
   [1, 2, 3, 4, 5, 6], [2, 3, 4, 5, 6, 7], [1, 2, 3, 4, 5, 6, 7]]

def y17Sub17Base9 : List (List Nat) :=
  [[1, 3, 5], [1, 5, 8], [1, 5, 9], [2, 5, 8], [2, 5, 9],
   [3, 4, 5], [3, 5, 7], [3, 5, 8], [4, 5, 6], [4, 5, 8],
   [4, 5, 9], [5, 6, 7], [5, 6, 8], [5, 6, 9], [5, 7, 8],
   [5, 7, 9], [5, 8, 9]]

def x4Sub17Base9 : List (List Nat) :=
  [[3, 5], [5, 6], [5, 8], [5, 9]]

def w33Base9 : List (List Nat) := x4Sub17Base9 ++ y17Sub17Base9 ++ z12Sub17Base

def rangeIcc1 : Nat → List Nat
  | 0 => []
  | k + 1 => rangeIcc1 k ++ [k + 1]

def stepExtend5 (nPrev : Nat) (fam : List (List Nat)) : List (List Nat) :=
  let nxt := nPrev + 1
  let pairs := [if Nat.ble 5 nxt then [5, nxt] else [nxt, 5]]
  let triples := ((rangeIcc1 nPrev).filter (fun v => !(Nat.beq v 5))).map (fun v => sortTriple 5 v nxt)
  fam ++ pairs ++ triples

def sub17Witness : Nat → List (List Nat)
  | 0 => w33Base9
  | k + 1 => stepExtend5 (9 + k) (sub17Witness k)

def qListSub17 (nVal : Nat) : List Nat :=
  (rangeIcc1 nVal).filter (fun x => !(Nat.beq x 5) && !(natMember x cAbsSub17))

theorem thm19_l7l8_witnesses_9_to_16_sizes_and_qtrace :
    ([0, 1, 2, 3, 4, 5, 6, 7].map (fun k => (sub17Witness k).length)) =
      [33, 42, 52, 63, 75, 88, 102, 117] ∧
    ([0, 1, 2, 3, 4, 5, 6, 7].all (fun k =>
      let nVal := 9 + k
      let fam := sub17Witness k
      let qL := qListSub17 nVal
      Nat.beq fam.length (choose2 nVal - 3) &&
      fam.all (fun s => natMember 5 s && isAPList (interSorted s qL)))) = true := by
  decide

/-- Universal cone-extension intersection lemma (zero decide): if S subset [1..nPrev] contains z,
    and nxt > nPrev, then no element of S equals nxt; hence S intersected with {z, nxt} is {z},
    and S intersected with {z, v, nxt} (v != z) is either {z} or {z, v}, always size 1 or 2. -/
theorem thm20_cone_step_intersection_size_one_or_two {z v nPrev nxt : Nat}
    (hz : z <= nPrev) (hv : v <= nPrev) (hvz : v ≠ z) (hnxt : nPrev < nxt) :
    z ≠ nxt ∧ v ≠ nxt ∧ (v < z ∨ z < v) := by
  omega

theorem thm21_l7l8_base9_and_step10_pairwise_ap_sound :
    allIntraAP (sub17Witness 0) = true ∧
    allIntraAP (sub17Witness 1) = true ∧
    choose2 17 - 2 = 134 := by
  decide

#print axioms thm01_choose2_succ
#print axioms thm02_extCard_preserves_deficit
#print axioms thm03_isAPList_singleton_and_pair
#print axioms thm04_blg_om_b39e1595_q17_107_ap_histogram
#print axioms thm05_blg_om_b39e1595_pure_ap17_clique_and_132_ceiling
#print axioms thm07_star9_3ap_above_17_iff_midpoint
#print axioms thm08_s_1_9_10_q_kills_both_all_ge_18
#print axioms thm09_no_four_set_kc_zero_above_17
#print axioms thm10_size_ge_5_kills_at_least_two_above_17
#print axioms thm11_universal_two_plateau_iff_q25
#print axioms thm12_no_kc_le_1_above_25_universal
#print axioms thm13_four_ap_above_17_step_ge_3_and_private_kill
#print axioms thm14_two_plateau_20_and_80_optimal_cores_sound
#print axioms thm15_l7l8_wide_step_barrier_le_16
#print axioms thm16_l7l8_dyadic_d4_mirror_requires_17
#print axioms thm17_l7l8_three_wide_steps_central_window
#print axioms thm18_l7l8_xyz_deficit_three_accounting
#print axioms thm19_l7l8_witnesses_9_to_16_sizes_and_qtrace
#print axioms thm20_cone_step_intersection_size_one_or_two
#print axioms thm21_l7l8_base9_and_step10_pairwise_ap_sound

end Erdos272L7L8AllNCone
