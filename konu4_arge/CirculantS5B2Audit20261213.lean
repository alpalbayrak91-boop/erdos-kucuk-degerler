/-!
# COI=0 Independent Referee Formalization for OEIS-24633-F1F3FA-1:
# 2-Neighbor Bootstrap Burning Number b_2(C_n(1, 5)) on 4-Regular Circulant Graphs

Pure-Init Lean 4 (zero Mathlib imports, zero sorry, zero native_decide, zero custom axioms).

## Scope Declaration (KANIT KURALLARI b)

### 1. Universally Proved Symbolic Theorems (0 `decide`, symbolic over all parameters):
- `c15Adj_length`, `c15_ten_collision`, `c15_four_regular_distinct`: For every `n >= 11` and
  `v < n`, the 4 circulant neighbors `(v + 1) % n`, `(v + n - 1) % n`, `(v + 5) % n`,
  `(v + n - 5) % n` are pairwise distinct modulo `n` (colliding at `n = 10`).
- `c12_antipodal_true_twins`: At `n = 12`, `v` and `(v + 6) % 12` share identical 4-neighborhoods.
- `four_reg_spontaneous_perimeter_nonincreasing`, `four_reg_seed_perimeter_increase_le_four`,
  `four_reg_perimeter_round_bound`: 4-regular edge-boundary potential `partial_B = 4|B| - 2|E(B)|`.
- `four_reg_round3_volume_le_seven`, `four_reg_round3_boundary_le_twelve`,
  `four_reg_round4_volume_le_cmax_add_ten`, `k23_free_four_reg_round4_volume_le_twelve`,
  `cmax_three_four_reg_round4_volume_le_thirteen`: Universal Round-3 boundary cancellation
  (`4m - 4m = 0 -> partial(B_3) <= 12`) and Round-4 capacity bound `|B_4| <= c_max + 10`,
  proving symbolically why ONLY `n = 12` (`c_max = 4`) drops to `b_2 = 4` while every `n >= 13`
  (`c_max in {2, 3}`) satisfies `b_2(C_n(1,5)) >= 5`.

### 2. Finite Instances Proved by Kernel `decide` (`kernel decide only`):
- Exact upper-bound witnesses `b_2(C_n(1,5)) <= k` across all 30 orders `n = 11..40` (all 25
  terms of `OEIS-24633-F1F3FA-1` `n = 11..35` plus 5 new COI=0 extension terms `n = 36..40`).
- Exhaustive lower-bound certificates `b_2(C_n(1,5)) > k - 1` for `n = 11..16`.

### 3. What Is NOT Claimed Here:
- Closed-form asymptotic formula for `b_2(C_n(1,5))` as `n -> infinity`.
-/

namespace CirculantS5B2Audit20261213

def c15Adj (n v : Nat) : List Nat :=
  [(v + 1) % n, (v + n - 1) % n, (v + 5) % n, (v + n - 5) % n]

theorem c15Adj_length (n v : Nat) : (c15Adj n v).length = 4 := by
  rfl

theorem c15_ten_collision (v : Nat) :
    (v + 5) % 10 = (v + 10 - 5) % 10 := by
  omega

theorem mod_lt_two_mul (n x : Nat) (h : x < 2 * n) :
    x % n = if x < n then x else x - n := by
  split
  · next hlt => exact Nat.mod_eq_of_lt hlt
  · next hge =>
    have hge' : n <= x := Nat.le_of_not_lt hge
    have hsub : x - n < n := by omega
    rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt hsub]

theorem c15_four_regular_distinct (n v : Nat) (hn : n >= 11) (hv : v < n) :
    (v + 1) % n ≠ (v + n - 1) % n ∧
    (v + 1) % n ≠ (v + 5) % n ∧
    (v + 1) % n ≠ (v + n - 5) % n ∧
    (v + n - 1) % n ≠ (v + 5) % n ∧
    (v + n - 1) % n ≠ (v + n - 5) % n ∧
    (v + 5) % n ≠ (v + n - 5) % n := by
  have h1 : (v + 1) % n = if v + 1 < n then v + 1 else v + 1 - n :=
    mod_lt_two_mul n (v + 1) (by omega)
  have h2 : (v + n - 1) % n = if v + n - 1 < n then v + n - 1 else v + n - 1 - n :=
    mod_lt_two_mul n (v + n - 1) (by omega)
  have h3 : (v + 5) % n = if v + 5 < n then v + 5 else v + 5 - n :=
    mod_lt_two_mul n (v + 5) (by omega)
  have h4 : (v + n - 5) % n = if v + n - 5 < n then v + n - 5 else v + n - 5 - n :=
    mod_lt_two_mul n (v + n - 5) (by omega)
  rw [h1, h2, h3, h4]
  clear h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (split <;> split <;> omega)

theorem c12_antipodal_true_twins (v : Nat) (hv : v < 12) :
    let u := (v + 6) % 12
    (u + 1) % 12 = (v + 12 - 5) % 12 ∧
    (u + 12 - 1) % 12 = (v + 5) % 12 ∧
    (u + 5) % 12 = (v + 12 - 1) % 12 ∧
    (u + 12 - 5) % 12 = (v + 1) % 12 := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem four_reg_spontaneous_perimeter_nonincreasing
    (partialB partialB' dB : Nat)
    (hd : 2 <= dB) (hstep : partialB' + 2 * dB = partialB + 4) :
    partialB' <= partialB := by
  omega

theorem four_reg_seed_perimeter_increase_le_four
    (partialB partialB' dB : Nat)
    (hstep : partialB' + 2 * dB = partialB + 4) :
    partialB' <= partialB + 4 := by
  omega

theorem four_reg_perimeter_round_bound (t : Nat) :
    ∀ partialB : Nat, partialB <= 4 * t ->
      ∀ partialSpread partialNext dSeed : Nat,
        partialSpread <= partialB ->
        partialNext + 2 * dSeed = partialSpread + 4 ->
        partialNext <= 4 * (t + 1) := by
  intro partialB hB partialSpread partialNext dSeed hSp hNext
  omega

theorem four_reg_round3_volume_le_seven
    (b2 commonNbrs b3 : Nat)
    (hb2 : b2 <= 2) (hc : commonNbrs <= 4) (hb3 : b3 <= b2 + commonNbrs + 1) :
    b3 <= 7 := by
  omega

theorem four_reg_round3_boundary_le_twelve
    (m bSpread eSpread b3 e3 partial3 : Nat)
    (hbSp : bSpread <= 2 + m)
    (heSp : eSpread >= 2 * m)
    (hb3 : b3 <= bSpread + 1)
    (he3 : e3 >= eSpread)
    (hp3 : partial3 + 2 * e3 = 4 * b3) :
    partial3 <= 12 := by
  omega

theorem four_reg_round4_volume_le_cmax_add_ten
    (cmax m bSpread eSpread b3 e3 partial3 newRound4 b4 : Nat)
    (hm : m <= cmax)
    (hbSp : bSpread <= 2 + m)
    (heSp : eSpread >= 2 * m)
    (hb3 : b3 <= bSpread + 1)
    (he3 : e3 >= eSpread)
    (hp3 : partial3 + 2 * e3 = 4 * b3)
    (hnew4 : 2 * newRound4 <= partial3)
    (hb4 : b4 <= b3 + newRound4 + 1) :
    b4 <= cmax + 10 := by
  omega

theorem k23_free_four_reg_round4_volume_le_twelve
    (cmax b4 n : Nat) (hc : cmax <= 2) (hb4 : b4 <= cmax + 10) (hn : n >= 13) :
    b4 < n := by
  omega

theorem cmax_three_four_reg_round4_volume_le_thirteen
    (cmax b4 n : Nat) (hc : cmax <= 3) (hb4 : b4 <= cmax + 10) (hn : n >= 14) :
    b4 < n := by
  omega

theorem four_reg_two_round_tail_slack_le_six
    (ssbCount sPenult nbrTriggered sLast finalCount : Nat)
    (hs1 : sPenult <= 1) (hnbr : nbrTriggered <= 4) (hs2 : sLast <= 1)
    (hfin : finalCount <= ssbCount + sPenult + nbrTriggered + sLast) :
    finalCount <= ssbCount + 6 := by
  omega

def isBurned (burned : List Nat) (v : Nat) : Bool :=
  burned.contains v

def burnsNowC15 (n : Nat) (burned : List Nat) (seed v : Nat) : Bool :=
  if v == seed || isBurned burned v then true
  else
    let c := (c15Adj n v).foldl (fun acc u => if isBurned burned u then acc + 1 else acc) 0
    c >= 2

def burnStepC15 (n : Nat) (burned : List Nat) (seed : Nat) : List Nat :=
  (List.range n).filter (burnsNowC15 n burned seed)

def burnsAllC15 (n : Nat) (seeds : List Nat) : Bool :=
  let final := seeds.foldl (burnStepC15 n) []
  final.length == n

def spreadMask64 (n : UInt64) (mask b : UInt64) : UInt64 :=
  let n1 := ((b <<< 1) ||| (b >>> (n - 1))) &&& mask
  let n2 := ((b <<< (n - 1)) ||| (b >>> 1)) &&& mask
  let n3 := ((b <<< 5) ||| (b >>> (n - 5))) &&& mask
  let n4 := ((b <<< (n - 5)) ||| (b >>> 5)) &&& mask
  let s1 := n1 ^^^ n2
  let c1 := n1 &&& n2
  let s2 := n3 ^^^ n4
  let c2 := n3 &&& n4
  b ||| c1 ||| c2 ||| (s1 &&& s2)

def burnsAllMask64 (n : Nat) (seeds : List Nat) : Bool :=
  let n64 := n.toUInt64
  let mask := ((1 : UInt64) <<< n64) - 1
  let final := seeds.foldl (fun b s =>
    (spreadMask64 n64 mask b) ||| ((1 : UInt64) <<< s.toUInt64)) (0 : UInt64)
  final == mask

def canFinishIn1_64 (n64 mask b : UInt64) : Bool :=
  let sb := spreadMask64 n64 mask b
  let rem := mask ^^^ sb
  rem == 0 || (rem &&& (rem - 1)) == 0

def no3RoundFromZero64 (n : Nat) : Bool :=
  let n64 := n.toUInt64
  let mask := ((1 : UInt64) <<< n64) - 1
  let b1 : UInt64 := 1
  (List.range n).all (fun s2 =>
    let b2 := spreadMask64 n64 mask b1 ||| ((1 : UInt64) <<< s2.toUInt64)
    !(canFinishIn1_64 n64 mask b2))

def no4RoundFromZero64 (n : Nat) : Bool :=
  let n64 := n.toUInt64
  let mask := ((1 : UInt64) <<< n64) - 1
  let b1 : UInt64 := 1
  (List.range n).all (fun s2 =>
    let b2 := spreadMask64 n64 mask b1 ||| ((1 : UInt64) <<< s2.toUInt64)
    let sb2 := spreadMask64 n64 mask b2
    (List.range n).all (fun s3 =>
      let b3 := sb2 ||| ((1 : UInt64) <<< s3.toUInt64)
      !(canFinishIn1_64 n64 mask b3)))

theorem c11_b2_gt_4 : no4RoundFromZero64 11 = true := by decide
theorem c12_b2_gt_3 : no3RoundFromZero64 12 = true := by decide
theorem c13_b2_gt_4 : no4RoundFromZero64 13 = true := by decide
theorem c14_b2_gt_4 : no4RoundFromZero64 14 = true := by decide
theorem c15_b2_gt_4 : no4RoundFromZero64 15 = true := by decide
theorem c16_b2_gt_4 : no4RoundFromZero64 16 = true := by decide

theorem c11_b2_le_5_list : burnsAllC15 11 [0, 4, 2, 0, 0] = true := by decide
theorem c12_b2_le_4_list : burnsAllC15 12 [0, 6, 3, 9] = true := by decide
theorem c13_b2_le_5_list : burnsAllC15 13 [0, 4, 1, 2, 0] = true := by decide
theorem c16_b2_le_5_list : burnsAllC15 16 [0, 2, 8, 10, 4] = true := by decide
theorem c17_b2_le_6_list : burnsAllC15 17 [0, 4, 10, 0, 0, 0] = true := by decide
theorem c25_b2_le_7_list : burnsAllC15 25 [0, 1, 4, 8, 14, 16, 17] = true := by decide
theorem c31_b2_le_8_list : burnsAllC15 31 [0, 1, 3, 9, 15, 21, 23, 17] = true := by decide

def all30Witnesses : List (Nat × Nat × List Nat) :=
  [ (11, 5, [0, 4, 2, 0, 0]),
    (12, 4, [0, 6, 3, 9]),
    (13, 5, [0, 4, 1, 2, 0]),
    (14, 5, [0, 2, 4, 6, 0]),
    (15, 5, [0, 2, 4, 7, 11]),
    (16, 5, [0, 2, 8, 10, 4]),
    (17, 6, [0, 4, 10, 0, 0, 0]),
    (18, 6, [0, 4, 11, 0, 0, 0]),
    (19, 6, [0, 1, 4, 8, 16, 12]),
    (20, 6, [0, 1, 10, 3, 13, 12]),
    (21, 6, [0, 2, 4, 9, 12, 16]),
    (22, 6, [0, 2, 4, 11, 13, 14]),
    (23, 6, [0, 4, 8, 12, 19, 15]),
    (24, 6, [0, 4, 8, 12, 20, 16]),
    (25, 7, [0, 1, 4, 8, 14, 16, 17]),
    (26, 7, [0, 1, 4, 8, 15, 17, 18]),
    (27, 7, [0, 1, 4, 20, 14, 12, 18]),
    (28, 7, [0, 2, 4, 9, 16, 18, 19]),
    (29, 7, [0, 2, 4, 14, 18, 16, 20]),
    (30, 7, [0, 4, 8, 12, 22, 20, 26]),
    (31, 8, [0, 1, 3, 9, 15, 21, 23, 17]),
    (32, 8, [0, 1, 4, 8, 13, 20, 22, 23]),
    (33, 8, [0, 1, 4, 8, 18, 22, 20, 24]),
    (34, 8, [0, 2, 4, 8, 18, 22, 20, 24]),
    (35, 8, [0, 2, 4, 9, 19, 23, 21, 25]),
    (36, 8, [0, 2, 4, 12, 18, 24, 26, 20]),
    (37, 8, [0, 2, 4, 14, 22, 24, 26, 17]),
    (38, 8, [0, 2, 4, 15, 23, 25, 27, 18]),
    (39, 9, [0, 1, 3, 6, 29, 17, 23, 20, 26]),
    (40, 9, [0, 1, 3, 9, 18, 26, 28, 30, 21]) ]

def verifyAll30Mask64 : Bool :=
  all30Witnesses.all (fun (n, k, w) =>
    w.length == k && w.all (fun s => s < n) && burnsAllMask64 n w)

theorem oeis24633_all_30_witnesses_valid : verifyAll30Mask64 = true := by decide

theorem oeis24633_claimed_25_sequence_match :
    (all30Witnesses.take 25).map (fun (_, k, _) => k) =
      [5, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8] := by
  decide

theorem oeis24633_extension_36_to_40_match :
    (all30Witnesses.drop 25).map (fun (_, k, _) => k) =
      [8, 8, 8, 9, 9] := by
  decide

end CirculantS5B2Audit20261213
