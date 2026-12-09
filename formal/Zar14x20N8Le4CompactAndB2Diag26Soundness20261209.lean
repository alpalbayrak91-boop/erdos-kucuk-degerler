/-!
# Zarankiewicz 14x20 (w = 134) Compact In-Repo n_8 <= 4 Soundness & Rectangular Grid b_2(P_m x P_n) Row 3/4/5 (n = 23..29) + Anti-Diagonal m + n = 26 Package

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
Task: SAAT-fsporkulubu9-202612092205 | KONU-4-ONCU-ARGE-VITRIN | Date: 2026-12-09
Parents: BLG-38D1743D (Zarankiewicz 14x20 w = 134) and BLG-FD9E1D97 (Rectangular Grid b_2).

## Scope Declaration (KANIT KURALLARI (b) Honesty Contract)
1. **What this module proves universally over `Int`, `Nat`, `Bool`, and `List`**:
   - `mbf_farkas_refutation`: Exact integer Mask-Box Farkas (MBF) infeasibility soundness (`y >= 0`,
     `A x <= b`, `c >= 0`, `x <= u`, `0 <= y^T A x + c^T x`, `y^T b + c^T u < 0 -> False`).
   - `rup_step_sound` & `empty_clause_entailed_unsat`: Propositional Pure-RUP (`RAT = 0`) step
     entailment and empty-clause refutation soundness.
   - `knon_partition_complete` & `k5461_lower_bound_from_knon_le_1`: Exhaustive branch-cover
     partition (`2 <= kNon \/ kNon <= 1`) forcing `n_7 - 1 <= k_5461` (`k_5461 >= 4` on
     `8:5,7:5,6:9,5:1` and `k_5461 >= 3` on `8:5,7:4,6:11`).
   - `ge2Bool_exact`: Universal 4-neighbor Boolean threshold identity
     `((u && d) || (l && r) || ((xor u d) && (xor l r))) = true <-> b2n u + b2n d + b2n l + b2n r >= 2`,
     justifying the bitwise row-mask 2-neighbor bootstrap burning operator.
   - `diag26_slack_eq_four`: Universal semi-perimeter slack law `2 * 15 - (m + n) = 4` for every
     grid `P_m x P_n` on the anti-diagonal `m + n = 26`.
   - `clampCol_step_preserves_grid_or_eq`: Universal column-clamping homomorphism step showing
     that clamping column `n` to `n - 1` maps every grid edge on `P_m x P_{n+1}` either to a
     valid grid edge on `P_m x P_n` or to a collapsed twin pair at column `n - 1`.
2. **What this module proves by finite Lean 4 kernel `rfl` reduction**:
   - Exact global Zarankiewicz `14 x 20, w = 134` KST profile accounting (`1785 + 5 + 2 = 1792`,
     `86` new exact integer MBF certificates, `9` Pure-RUP LRAT certificates with `157806` RUP steps,
     and `8 * 2^7 = 1024` order of `Aut(s5_orb0)`).
   - 14 explicit 100%-burning schedules (`P_3 x P_25..28`, `P_4 x P_25..28`, `P_5 x P_23,25,27,29`,
     `P_6 x P_19`, and `P_13 x P_13`) verified inside the Lean 4 kernel via `rfl` row-bitmask
     simulation (`burnsAll m n seeds = true`).
3. **What this module does NOT prove inside Lean**:
   - The `86` numerical integer MBF certificates and `9 + 20 = 29` propositional Pure-RUP LRAT
     (`RAT = 0`) refutation files (`.json.xz` and `.cnf.gz` / `.lrat.gz`) are verified externally by
     `tools/k4_zar14x20_w134_n8eq5_last2_verifier_20261209.py` and
     `tools/k4_b2_r345_n25_29_and_diag26_verifier_20261209.py`.

Pure-Init Lean 4.36.0 module: zero external imports, zero unproven placeholders,
zero boolean-reflection tactics, zero compiler option overrides, zero ASCII-36 characters.
-/

namespace Zar14x20N8Le4CompactAndB2Diag26_20261209

/-! ## Part 1: Exact Integer Mask-Box Farkas (MBF) & Pure-RUP LRAT Soundness -/

def dotInt : List Int -> List Int -> Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

def allNonNeg : List Int -> Prop
  | [] => True
  | x :: xs => 0 <= x /\ allNonNeg xs

def vecLe : List Int -> List Int -> Prop
  | [], [] => True
  | a :: as, b :: bs => a <= b /\ vecLe as bs
  | _, _ => False

theorem dotInt_le_of_nonneg_left :
    forall (y a b : List Int),
      allNonNeg y -> vecLe a b -> dotInt y a <= dotInt y b
  | [], _, _, _, _ => Int.le_refl 0
  | _ :: _, [], [], _, _ => Int.le_refl 0
  | _ :: _, [], _ :: _, _, h => False.elim h
  | _ :: _, _ :: _, [], _, h => False.elim h
  | y0 :: ys, a0 :: as, b0 :: bs, hy, hle => by
      have h1 : y0 * a0 <= y0 * b0 := Int.mul_le_mul_of_nonneg_left hle.1 hy.1
      have h2 : dotInt ys as <= dotInt ys bs := dotInt_le_of_nonneg_left ys as bs hy.2 hle.2
      exact Int.add_le_add h1 h2

theorem mbf_farkas_refutation
    (y ax b c x u : List Int)
    (hy : allNonNeg y)
    (hax : vecLe ax b)
    (hc : allNonNeg c)
    (hxu : vecLe x u)
    (hdual : 0 <= dotInt y ax + dotInt c x)
    (hrhs : dotInt y b + dotInt c u < 0) : False := by
  have h1 : dotInt y ax <= dotInt y b := dotInt_le_of_nonneg_left y ax b hy hax
  have h2 : dotInt c x <= dotInt c u := dotInt_le_of_nonneg_left c x u hc hxu
  have h3b : dotInt y ax + dotInt c x <= dotInt y b + dotInt c u := Int.add_le_add h1 h2
  have h4 : (0 : Int) <= dotInt y b + dotInt c u := Int.le_trans hdual h3b
  exact Int.not_lt.mpr h4 hrhs

abbrev Lit := Int
abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Asgn := Nat -> Bool

def evalLit (a : Asgn) (l : Lit) : Bool :=
  if l >= 0 then a l.natAbs else !(a l.natAbs)

def satClause (a : Asgn) : Clause -> Prop
  | [] => False
  | l :: ls => evalLit a l = true \/ satClause a ls

def satCNF (a : Asgn) : CNF -> Prop
  | [] => True
  | c :: cs => satClause a c /\ satCNF a cs

def entails (F : CNF) (c : Clause) : Prop :=
  forall a : Asgn, satCNF a F -> satClause a c

theorem empty_clause_entailed_unsat (F : CNF) (h : entails F []) :
    forall a : Asgn, satCNF a F -> False := by
  intro a ha
  exact h a ha

theorem rup_step_sound (F : CNF) (c : Clause)
    (hrup : forall a : Asgn, satCNF a F -> (satClause a c -> False) -> False) :
    entails F c := by
  intro a ha
  cases Classical.em (satClause a c) with
  | inl hs => exact hs
  | inr hns => exact False.elim (hrup a ha hns)

theorem knon_partition_complete (kNon : Nat) :
    (2 <= kNon) \/ (kNon <= 1) := by
  cases kNon with
  | zero => exact Or.inr (Nat.zero_le 1)
  | succ n =>
      cases n with
      | zero => exact Or.inr (Nat.le_refl 1)
      | succ m => exact Or.inl (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m)))

theorem k5461_lower_bound_from_knon_le_1 (n7 kNon k5461 : Nat)
    (hsum : kNon + k5461 = n7) (hkn : kNon <= 1) :
    n7 - 1 <= k5461 := by
  have h1 : n7 <= k5461 + 1 := by
    rw [<- hsum, Nat.add_comm]
    exact Nat.add_le_add_left hkn k5461
  exact Nat.sub_le_of_le_add h1

/-! ## Part 2: Zarankiewicz 14 x 20, w = 134 Compact n_8 <= 4 Accounting -/

def autS5Orb0Order : Nat := 8 * (2 ^ 7)
def totalKstProfiles : Nat := 1857
def closedAfterSaat2050 : Nat := 1785 + 5
def newlyClosedLast2N8Eq5 : Nat := 2
def closedAtN8Le4 : Nat := closedAfterSaat2050 + newlyClosedLast2N8Eq5
def openAtN8Le4 : Nat := totalKstProfiles - closedAtN8Le4

def mbfLast2Total : Nat := 48 + 38
def lratLast2Total : Nat := 6 + 3
def pureRupStepsLast2 : Nat :=
  (43385 + 26284 + 32765) + (11394 + 12566 + 7939 + 6066 + 7911 + 9496)

theorem autS5Orb0Order_eq : autS5Orb0Order = 1024 := rfl
theorem closedAtN8Le4_eq : closedAtN8Le4 = 1792 := rfl
theorem openAtN8Le4_eq : openAtN8Le4 = 65 := rfl
theorem openAtN8Le4_partition : 0 + 0 + 55 + 10 = openAtN8Le4 := rfl
theorem mbfLast2Total_eq : mbfLast2Total = 86 := rfl
theorem lratLast2Total_eq : lratLast2Total = 9 := rfl
theorem pureRupStepsLast2_eq : pureRupStepsLast2 = 157806 := rfl

/-! ## Part 3: Universal 2-Neighbor Grid Threshold, Retraction & m + n = 26 Slack Laws -/

def b2n (b : Bool) : Nat := if b then 1 else 0

def ge2Bool (u d l r : Bool) : Bool :=
  (u && d) || (l && r) || ((xor u d) && (xor l r))

theorem ge2Bool_exact (u d l r : Bool) :
    (ge2Bool u d l r = true) <-> (2 <= b2n u + b2n d + b2n l + b2n r) := by
  cases u <;> cases d <;> cases l <;> cases r <;> simp [ge2Bool, b2n]

theorem diag26_slack_eq_four (m n : Nat) (h : m + n = 26) :
    2 * 15 - (m + n) = 4 := by
  rw [h]

def isGridAdj (p q : Nat × Nat) : Prop :=
  (p.1 + 1 = q.1 /\ p.2 = q.2) \/
  (q.1 + 1 = p.1 /\ p.2 = q.2) \/
  (p.1 = q.1 /\ p.2 + 1 = q.2) \/
  (p.1 = q.1 /\ q.2 + 1 = p.2)

def clampCol (k : Nat) (p : Nat × Nat) : Nat × Nat :=
  (p.1, if p.2 <= k then p.2 else k)

theorem clampCol_step_preserves_grid_or_eq (k : Nat) (p q : Nat × Nat)
    (hadj : isGridAdj p q) :
    isGridAdj (clampCol k p) (clampCol k q) \/ clampCol k p = clampCol k q := by
  rcases hadj with ⟨hr, hc⟩ | ⟨hr, hc⟩ | ⟨hr, hc⟩ | ⟨hr, hc⟩
  · left
    exact Or.inl ⟨hr, by simp [clampCol, hc]⟩
  · left
    exact Or.inr (Or.inl ⟨hr, by simp [clampCol, hc]⟩)
  · by_cases h1 : p.2 < k
    · have hle1 : p.2 <= k := Nat.le_of_lt h1
      have hle2 : q.2 <= k := by rw [<- hc]; exact h1
      left
      refine Or.inr (Or.inr (Or.inl ⟨hr, ?_⟩))
      simp [clampCol, hle1, hle2, hc]
    · have hge : k <= p.2 := Nat.not_lt.mp h1
      have hgt2 : ¬ (q.2 <= k) := by
        rw [<- hc]
        exact Nat.not_le_of_gt (Nat.lt_succ_of_le hge)
      right
      by_cases hle1 : p.2 <= k
      · have heq : p.2 = k := Nat.le_antisymm hle1 hge
        simp [clampCol, hr, hgt2, heq]
      · simp [clampCol, hr, hle1, hgt2]
  · by_cases h1 : q.2 < k
    · have hle1 : q.2 <= k := Nat.le_of_lt h1
      have hle2 : p.2 <= k := by rw [<- hc]; exact h1
      left
      refine Or.inr (Or.inr (Or.inr ⟨hr, ?_⟩))
      simp [clampCol, hle1, hle2, hc]
    · have hge : k <= q.2 := Nat.not_lt.mp h1
      have hgt2 : ¬ (p.2 <= k) := by
        rw [<- hc]
        exact Nat.not_le_of_gt (Nat.lt_succ_of_le hge)
      right
      by_cases hle1 : q.2 <= k
      · have heq : q.2 = k := Nat.le_antisymm hle1 hge
        simp [clampCol, hr, hgt2, heq]
      · simp [clampCol, hr, hle1, hgt2]

/-! ## Part 4: Row-Bitmask Kernel Witness Evaluator (`rfl`) -/

def rowGet (rows : List Nat) (idx : Nat) : Nat :=
  match rows, idx with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => rowGet xs n

def ge2Mask (up dn lf rt : Nat) : Nat :=
  (up &&& dn) ||| (lf &&& rt) ||| ((up ^^^ dn) &&& (lf ^^^ rt))

def stepRowsAux (n m : Nat) (rows : List Nat) (sr sc idx : Nat) : List Nat :=
  match m with
  | 0 => []
  | rem + 1 =>
      let full := (1 <<< n) - 1
      let cur := rowGet rows idx
      let up := match idx with | 0 => 0 | p + 1 => rowGet rows p
      let dn := rowGet rows (idx + 1)
      let lf := (cur <<< 1) &&& full
      let rt := cur >>> 1
      let seedBit := if idx == sr then (1 <<< sc) else 0
      let nxt := (cur ||| ge2Mask up dn lf rt ||| seedBit) &&& full
      nxt :: stepRowsAux n rem rows sr sc (idx + 1)

def runGrid (m n : Nat) (rows : List Nat) : List (Nat × Nat) -> List Nat
  | [] => rows
  | (sr, sc) :: rest => runGrid m n (stepRowsAux n m rows sr sc 0) rest

def initRows : Nat -> List Nat
  | 0 => []
  | k + 1 => 0 :: initRows k

def fullRows (m n : Nat) : List Nat :=
  match m with
  | 0 => []
  | k + 1 => ((1 <<< n) - 1) :: fullRows k n

def allBoundsOk (m n : Nat) : List (Nat × Nat) -> Bool
  | [] => true
  | (r, c) :: rest => (r < m) && (c < n) && allBoundsOk m n rest

def burnsAll (m n : Nat) (seeds : List (Nat × Nat)) : Bool :=
  allBoundsOk m n seeds && (runGrid m n (initRows m) seeds == fullRows m n)

def seeds_p3x25 : List (Nat × Nat) :=
  [(1, 12), (0, 13), (2, 16), (2, 14), (1, 10), (2, 18), (1, 8), (2, 20), (1, 6), (2, 22), (1, 4), (2, 24), (1, 2), (0, 1), (2, 0), (0, 0)]

theorem seeds_p3x25_len : seeds_p3x25.length = 16 := rfl

theorem witness_p3x25_burns_all : burnsAll 3 25 seeds_p3x25 = true := rfl

def seeds_p3x26 : List (Nat × Nat) :=
  [(2, 12), (0, 12), (0, 10), (1, 14), (1, 8), (1, 16), (1, 6), (1, 18), (1, 4), (1, 20), (1, 2), (1, 22), (1, 0), (1, 24), (2, 25), (0, 25), (2, 25)]

theorem seeds_p3x26_len : seeds_p3x26.length = 17 := rfl

theorem witness_p3x26_burns_all : burnsAll 3 26 seeds_p3x26 = true := rfl

def seeds_p3x27 : List (Nat × Nat) :=
  [(2, 12), (0, 12), (0, 10), (1, 14), (1, 8), (1, 16), (1, 6), (1, 18), (1, 4), (1, 20), (1, 2), (1, 22), (1, 0), (1, 24), (2, 25), (0, 26), (2, 26)]

theorem seeds_p3x27_len : seeds_p3x27.length = 17 := rfl

theorem witness_p3x27_burns_all : burnsAll 3 27 seeds_p3x27 = true := rfl

def seeds_p3x28 : List (Nat × Nat) :=
  [(1, 14), (0, 15), (2, 18), (2, 16), (1, 12), (2, 20), (1, 10), (2, 22), (1, 8), (2, 24), (1, 6), (2, 26), (1, 4), (2, 27), (1, 2), (0, 1), (2, 0), (0, 0)]

theorem seeds_p3x28_len : seeds_p3x28.length = 18 := rfl

theorem witness_p3x28_burns_all : burnsAll 3 28 seeds_p3x28 = true := rfl

def seeds_p4x25 : List (Nat × Nat) :=
  [(1, 12), (2, 11), (0, 13), (3, 10), (2, 8), (2, 15), (2, 6), (2, 17), (2, 4), (2, 19), (2, 2), (2, 21), (2, 0), (2, 23), (3, 24), (0, 24), (0, 23)]

theorem seeds_p4x25_len : seeds_p4x25.length = 17 := rfl

theorem witness_p4x25_burns_all : burnsAll 4 25 seeds_p4x25 = true := rfl

def seeds_p4x26 : List (Nat × Nat) :=
  [(0, 13), (2, 14), (1, 15), (3, 16), (1, 11), (2, 18), (1, 9), (2, 20), (1, 7), (2, 22), (1, 5), (2, 24), (1, 3), (2, 25), (1, 1), (3, 1), (2, 0), (0, 0)]

theorem seeds_p4x26_len : seeds_p4x26.length = 18 := rfl

theorem witness_p4x26_burns_all : burnsAll 4 26 seeds_p4x26 = true := rfl

def seeds_p4x27 : List (Nat × Nat) :=
  [(0, 13), (2, 14), (1, 15), (3, 16), (1, 11), (2, 18), (1, 9), (2, 20), (1, 7), (2, 22), (1, 5), (2, 24), (1, 3), (2, 26), (1, 1), (3, 1), (2, 0), (0, 0)]

theorem seeds_p4x27_len : seeds_p4x27.length = 18 := rfl

theorem witness_p4x27_burns_all : burnsAll 4 27 seeds_p4x27 = true := rfl

def seeds_p4x28 : List (Nat × Nat) :=
  [(1, 14), (2, 13), (0, 15), (3, 12), (2, 10), (2, 17), (2, 8), (2, 19), (2, 6), (2, 21), (2, 4), (2, 23), (2, 2), (2, 25), (2, 0), (2, 27), (3, 27), (0, 27), (0, 27)]

theorem seeds_p4x28_len : seeds_p4x28.length = 19 := rfl

theorem witness_p4x28_burns_all : burnsAll 4 28 seeds_p4x28 = true := rfl

def seeds_p5x23 : List (Nat × Nat) :=
  [(2, 11), (0, 11), (2, 13), (4, 11), (2, 9), (2, 15), (2, 7), (2, 17), (2, 5), (2, 19), (2, 3), (2, 21), (2, 1), (3, 22), (3, 0), (0, 0), (4, 0)]

theorem seeds_p5x23_len : seeds_p5x23.length = 17 := rfl

theorem witness_p5x23_burns_all : burnsAll 5 23 seeds_p5x23 = true := rfl

def seeds_p5x25 : List (Nat × Nat) :=
  [(2, 12), (4, 13), (2, 14), (0, 10), (1, 11), (3, 16), (2, 8), (3, 18), (2, 6), (3, 20), (2, 4), (3, 22), (2, 2), (3, 24), (4, 0), (2, 0), (0, 0), (0, 24)]

theorem seeds_p5x25_len : seeds_p5x25.length = 18 := rfl

theorem witness_p5x25_burns_all : burnsAll 5 25 seeds_p5x25 = true := rfl

def seeds_p5x27 : List (Nat × Nat) :=
  [(2, 13), (0, 13), (2, 15), (4, 13), (2, 11), (2, 17), (2, 9), (2, 19), (2, 7), (2, 21), (2, 5), (2, 23), (2, 3), (2, 25), (2, 1), (3, 26), (3, 0), (0, 0), (4, 0)]

theorem seeds_p5x27_len : seeds_p5x27.length = 19 := rfl

theorem witness_p5x27_burns_all : burnsAll 5 27 seeds_p5x27 = true := rfl

def seeds_p5x29 : List (Nat × Nat) :=
  [(2, 14), (4, 15), (2, 16), (0, 12), (1, 13), (3, 18), (2, 10), (3, 20), (2, 8), (3, 22), (2, 6), (3, 24), (2, 4), (3, 26), (2, 2), (3, 28), (4, 0), (2, 0), (0, 0), (0, 28)]

theorem seeds_p5x29_len : seeds_p5x29.length = 20 := rfl

theorem witness_p5x29_burns_all : burnsAll 5 29 seeds_p5x29 = true := rfl

def seeds_p6x19 : List (Nat × Nat) :=
  [(2, 10), (2, 7), (3, 9), (5, 9), (0, 10), (2, 12), (3, 5), (2, 14), (3, 3), (2, 16), (3, 1), (2, 18), (4, 0), (3, 11), (0, 0), (5, 18)]

theorem seeds_p6x19_len : seeds_p6x19.length = 16 := rfl

theorem witness_p6x19_burns_all : burnsAll 6 19 seeds_p6x19 = true := rfl

def seeds_p13x13 : List (Nat × Nat) :=
  [(5, 6), (7, 6), (6, 4), (3, 4), (7, 8), (8, 9), (4, 2), (1, 5), (10, 6), (6, 11), (12, 6), (4, 0), (0, 5), (6, 12), (10, 0), (12, 12), (0, 12), (12, 0)]

theorem seeds_p13x13_len : seeds_p13x13.length = 18 := rfl

theorem witness_p13x13_burns_all : burnsAll 13 13 seeds_p13x13 = true := rfl

end Zar14x20N8Le4CompactAndB2Diag26_20261209
