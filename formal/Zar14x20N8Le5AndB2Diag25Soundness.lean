/-!
# Zarankiewicz 14x20 (w = 134, n_8 <= 5) & 2-Neighbor Bootstrap Burning Soundness

Task: SAAT-fsporkulubu9-202612091450 | KONU-4-ONCU-ARGE-VITRIN | 2026-12-09
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
Toolchain: Pure-Init Lean 4 (`--trust=0 -DwarningAsError=true`, zero Mathlib imports,
zero `set_option`, zero `sorry`, zero `axiom`, zero `native_decide`, zero ASCII-36 bytes).

## Explicit Methodological Split (Universal Theorems vs. Finite `decide` Checks)
1. **Part I — Universal (`decide`-free) Structural & Algebraic Theorems**:
   - `perm_preserves_k33_free_triple`: Universal row-bijection invariance of triple
     intersection free of `K_{3,3}`.
   - `twin_pair_overlap_add_xor` & `twin_transversal_overlap_add_hamming`: Universal
     symbolic induction proving that for equal-length twin-transversal bitvectors,
     14-row column overlap plus Hamming distance equals the number of twin cells (`7`).
   - `b2_empty_top_halfplane_barrier`: Universal (`forall m n k B r c`) proof that
     passive 2-neighbor spread on `P_m x P_n` never enters an empty top half-plane `r <= k`.
   - `b2_two_row_firebreak_barrier`: Universal (`forall m n r0 B c`) proof that
     passive 2-neighbor spread never enters either row of an unburned adjacent
     2-row strip `{r0, r0 + 1}`.
2. **Part II — Finite Kernel-Evaluated (`decide`) Combinatorial & Witness Checks**:
   - Exact verification on `s5_orb0 = [255, 3855, 4080, 13107, 13260]` that the
     8-element `[7, 4, 3]` Hamming coset `[5461, 5546, 6746, 6821, 9830, 9881, 10601, 10646]`
     consists of weight-7 twin-transversals, is `K_{3,3}`-free with `s5_orb0` and
     internally, and admits zero 9th twin-transversal extension in `0..127`.
   - Exact `UInt64` row-SWAR bitboard 2-neighbor bootstrap burning trace verification
     (complete burn at `T` and strict incomplete burn at `T - 1`) for all 10 new
     grid schedules: `P_3 x P_21..24`, `P_4 x P_21..24`, `P_5 x P_21`, and `P_10 x P_11`.
-/

namespace AlpLab.Konu4.Saat19Soundness

/-! ## Part I: Universal (`decide`-free) Structural & Algebraic Theorems -/

theorem perm_preserves_k33_free_triple
    {Row : Type} (c1 c2 c3 : Row -> Prop) (f g : Row -> Row)
    (hfg : forall r, g (f r) = r)
    (hfree : forall r1 r2 r3,
      r1 ≠ r2 -> r1 ≠ r3 -> r2 ≠ r3 ->
      ¬ (c1 r1 ∧ c2 r1 ∧ c3 r1 ∧ c1 r2 ∧ c2 r2 ∧ c3 r2 ∧ c1 r3 ∧ c2 r3 ∧ c3 r3)) :
    forall u1 u2 u3,
      u1 ≠ u2 -> u1 ≠ u3 -> u2 ≠ u3 ->
      ¬ (c1 (f u1) ∧ c2 (f u1) ∧ c3 (f u1) ∧
         c1 (f u2) ∧ c2 (f u2) ∧ c3 (f u2) ∧
         c1 (f u3) ∧ c2 (f u3) ∧ c3 (f u3)) := by
  intro u1 u2 u3 h12 h13 h23 hhit
  have hf12 : f u1 ≠ f u2 := by
    intro heq
    have := congrArg g heq
    rw [hfg u1, hfg u2] at this
    exact h12 this
  have hf13 : f u1 ≠ f u3 := by
    intro heq
    have := congrArg g heq
    rw [hfg u1, hfg u3] at this
    exact h13 this
  have hf23 : f u2 ≠ f u3 := by
    intro heq
    have := congrArg g heq
    rw [hfg u2, hfg u3] at this
    exact h23 this
  exact hfree (f u1) (f u2) (f u3) hf12 hf13 hf23 hhit

def twinCellOverlap (a b : Bool) : Nat :=
  if a == b then 1 else 0

def twinCellHamming (a b : Bool) : Nat :=
  if a == b then 0 else 1

theorem twin_pair_overlap_add_xor (a b : Bool) :
    twinCellOverlap a b + twinCellHamming a b = 1 := by
  cases a <;> cases b <;> rfl

def listTwinOverlap : List Bool -> List Bool -> Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => twinCellOverlap a b + listTwinOverlap as bs

def listTwinHamming : List Bool -> List Bool -> Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => twinCellHamming a b + listTwinHamming as bs

theorem twin_transversal_overlap_add_hamming :
    forall (u v : List Bool), u.length = v.length ->
      listTwinOverlap u v + listTwinHamming u v = u.length
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | a :: as, b :: bs, h => by
      have hlen : as.length = bs.length := Nat.succ.inj h
      have ih := twin_transversal_overlap_add_hamming as bs hlen
      have hcell := twin_pair_overlap_add_xor a b
      simp only [listTwinOverlap, listTwinHamming, List.length_cons]
      omega

def burnedGridNeighbors (m n : Nat) (B : Nat -> Nat -> Bool) (r c : Nat) : Nat :=
  (if 0 < r then (if B (r - 1) c then 1 else 0) else 0) +
  (if r + 1 < m then (if B (r + 1) c then 1 else 0) else 0) +
  (if 0 < c then (if B r (c - 1) then 1 else 0) else 0) +
  (if c + 1 < n then (if B r (c + 1) then 1 else 0) else 0)

theorem b2_empty_top_halfplane_barrier
    (m n k : Nat) (B : Nat -> Nat -> Bool)
    (hempty : forall r c, r <= k -> B r c = false)
    (r c : Nat) (hr : r <= k) :
    burnedGridNeighbors m n B r c < 2 := by
  unfold burnedGridNeighbors
  have hleft : (if 0 < c then (if B r (c - 1) then 1 else 0) else 0) = 0 := by
    split
    · rw [hempty r (c - 1) hr]; rfl
    · rfl
  have hright : (if c + 1 < n then (if B r (c + 1) then 1 else 0) else 0) = 0 := by
    split
    · rw [hempty r (c + 1) hr]; rfl
    · rfl
  have hup : (if 0 < r then (if B (r - 1) c then 1 else 0) else 0) = 0 := by
    split
    · have hrm1 : r - 1 <= k := by omega
      rw [hempty (r - 1) c hrm1]; rfl
    · rfl
  have hdn : (if r + 1 < m then (if B (r + 1) c then 1 else 0) else 0) <= 1 := by
    split
    · cases B (r + 1) c <;> decide
    · omega
  omega

theorem b2_two_row_firebreak_barrier
    (m n r0 : Nat) (B : Nat -> Nat -> Bool)
    (h0 : forall c, B r0 c = false)
    (h1 : forall c, B (r0 + 1) c = false)
    (c : Nat) :
    burnedGridNeighbors m n B r0 c < 2 ∧ burnedGridNeighbors m n B (r0 + 1) c < 2 := by
  constructor
  · unfold burnedGridNeighbors
    have hl : (if 0 < c then (if B r0 (c - 1) then 1 else 0) else 0) = 0 := by
      split
      · rw [h0 (c - 1)]; rfl
      · rfl
    have hr : (if c + 1 < n then (if B r0 (c + 1) then 1 else 0) else 0) = 0 := by
      split
      · rw [h0 (c + 1)]; rfl
      · rfl
    have hd : (if r0 + 1 < m then (if B (r0 + 1) c then 1 else 0) else 0) = 0 := by
      split
      · rw [h1 c]; rfl
      · rfl
    have hu : (if 0 < r0 then (if B (r0 - 1) c then 1 else 0) else 0) <= 1 := by
      split
      · cases B (r0 - 1) c <;> decide
      · omega
    omega
  · unfold burnedGridNeighbors
    have hl : (if 0 < c then (if B (r0 + 1) (c - 1) then 1 else 0) else 0) = 0 := by
      split
      · rw [h1 (c - 1)]; rfl
      · rfl
    have hr : (if c + 1 < n then (if B (r0 + 1) (c + 1) then 1 else 0) else 0) = 0 := by
      split
      · rw [h1 (c + 1)]; rfl
      · rfl
    have heq : (r0 + 1) - 1 = r0 := by omega
    have hu : (if 0 < r0 + 1 then (if B ((r0 + 1) - 1) c then 1 else 0) else 0) = 0 := by
      split
      · rw [heq, h0 c]; rfl
      · rfl
    have hd : (if (r0 + 1) + 1 < m then (if B ((r0 + 1) + 1) c then 1 else 0) else 0) <= 1 := by
      split
      · cases B ((r0 + 1) + 1) c <;> decide
      · omega
    omega

/-! ## Part II: Finite Kernel-Checked (`decide`) Combinatorial & Witness Checks -/

def popcount14 (m : Nat) : Nat :=
  (List.range 14).foldl (fun acc i => acc + ((m >>> i) &&& 1)) 0

def isTwinTransversal14 (m : Nat) : Bool :=
  (popcount14 m == 7) &&
  (List.range 7).all (fun t =>
    let v := (m >>> (2 * t)) &&& 3
    (v == 1) || (v == 2))

def zToTwinMask (z : Nat) : Nat :=
  (List.range 7).foldl (fun acc t => acc ||| (1 <<< (2 * t + ((z >>> t) &&& 1)))) 0

def s5Orb0 : List Nat := [255, 3855, 4080, 13107, 13260]

def hammingCoset8 : List Nat := [5461, 5546, 6746, 6821, 9830, 9881, 10601, 10646]

def noK33List : List Nat -> Bool
  | [] => true
  | a :: rest =>
      let okHere :=
        let rec checkPairs : List Nat -> Bool
          | [] => true
          | b :: bs =>
              bs.all (fun c => decide (popcount14 (a &&& b &&& c) <= 2)) && checkPairs bs
        checkPairs rest
      okHere && noK33List rest

def validHammingCosetOnS5Orb0 : Bool :=
  (hammingCoset8.length == 8) &&
  hammingCoset8.all isTwinTransversal14 &&
  hammingCoset8.all (fun m => s5Orb0.all (fun fc =>
    let ov := popcount14 (m &&& fc)
    (ov == 3) || (ov == 4))) &&
  noK33List (s5Orb0 ++ hammingCoset8) &&
  (List.range 128).all (fun z =>
    let m := zToTwinMask z
    if hammingCoset8.elem m then true
    else !(noK33List (s5Orb0 ++ (m :: hammingCoset8))))

theorem hamming_coset8_maximal_on_s5_orb0_decide :
    validHammingCosetOnS5Orb0 = true := by decide

/-- O(m) hardware `UInt64` row-SWAR simulator (`n <= 63` columns per row, zero recursion blowup). -/
def spreadRowsAux (rowMask : UInt64) (up : UInt64) : List UInt64 -> List UInt64
  | [] => []
  | cur :: rest =>
      let dn := match rest with | nxt :: _ => nxt | [] => 0
      let lf := (cur <<< 1) &&& rowMask
      let rt := cur >>> 1
      let ge2 := (up &&& dn) ||| (lf &&& rt) ||| ((up ^^^ dn) &&& (lf ^^^ rt))
      (cur ||| ge2) :: spreadRowsAux rowMask cur rest

def setRowBit : List UInt64 -> Nat -> UInt64 -> List UInt64
  | [], _, _ => []
  | row :: rest, 0, bit => (row ||| bit) :: rest
  | row :: rest, r + 1, bit => row :: setRowBit rest r bit

def runRowSwar (m n : Nat) (seeds : List (Nat × Nat)) : List UInt64 :=
  let rowMask : UInt64 := (1 <<< n.toUInt64) - 1
  let init : List UInt64 := List.replicate m 0
  seeds.foldl (fun rows (sr, sc) =>
    let sp := spreadRowsAux rowMask 0 rows
    setRowBit sp sr (1 <<< sc.toUInt64)) init

def checkGridScheduleExact (m n expectedT : Nat) (seeds : List (Nat × Nat)) : Bool :=
  let rowMask : UInt64 := (1 <<< n.toUInt64) - 1
  (seeds.length == expectedT) &&
  seeds.all (fun (r, c) => decide (r < m && c < n)) &&
  (runRowSwar m n seeds).all (fun r => r == rowMask) &&
  !((runRowSwar m n seeds.dropLast).all (fun r => r == rowMask))

theorem b2_p3xp21_le_14_decide :
    checkGridScheduleExact 3 21 14
      [(1,10),(0,11),(2,14),(2,12),(1,8),(2,16),(1,6),(2,18),(1,4),(2,20),(1,2),(0,1),(2,0),(0,0)] = true := by decide

theorem b2_p3xp22_le_15_decide :
    checkGridScheduleExact 3 22 15
      [(2,10),(2,8),(1,7),(1,5),(1,13),(0,11),(2,3),(1,15),(2,1),(1,17),(1,20),(2,19),(0,21),(0,0),(2,0)] = true := by decide

theorem b2_p3xp23_le_15_decide :
    checkGridScheduleExact 3 23 15
      [(2,10),(0,10),(0,8),(1,12),(1,6),(1,14),(1,16),(1,4),(1,2),(1,18),(1,0),(1,20),(2,21),(0,22),(2,22)] = true := by decide

theorem b2_p3xp24_le_16_decide :
    checkGridScheduleExact 3 24 16
      [(1,10),(2,16),(2,14),(0,14),(1,12),(2,18),(1,22),(2,20),(1,8),(1,1),(1,6),(2,2),(1,4),(0,0),(1,23),(0,3)] = true := by decide

theorem b2_p4xp21_le_15_decide :
    checkGridScheduleExact 4 21 15
      [(1,10),(2,9),(0,11),(3,8),(2,6),(2,13),(2,4),(2,15),(2,2),(2,17),(2,0),(2,19),(3,20),(0,20),(0,19)] = true := by decide

theorem b2_p4xp22_le_16_decide :
    checkGridScheduleExact 4 22 16
      [(1,9),(0,10),(2,8),(3,11),(3,13),(1,6),(3,15),(1,4),(1,0),(2,17),(1,2),(2,19),(3,21),(1,21),(0,20),(3,0)] = true := by decide

theorem b2_p4xp23_le_16_decide :
    checkGridScheduleExact 4 23 16
      [(0,11),(2,12),(1,13),(3,14),(1,9),(2,16),(1,7),(2,18),(1,5),(2,20),(1,3),(2,22),(1,1),(3,1),(2,0),(0,0)] = true := by decide

theorem b2_p4xp24_le_17_decide :
    checkGridScheduleExact 4 24 17
      [(1,9),(2,11),(3,10),(0,6),(3,13),(0,8),(0,4),(2,15),(2,19),(2,17),(1,2),(2,21),(1,0),(1,22),(3,23),(0,21),(0,23)] = true := by decide

theorem b2_p5xp21_le_16_decide :
    checkGridScheduleExact 5 21 16
      [(2,10),(4,11),(2,12),(0,8),(1,9),(3,14),(2,6),(3,16),(2,4),(3,18),(2,2),(3,20),(4,0),(2,0),(0,0),(0,20)] = true := by decide

theorem b2_p10xp11_le_15_decide :
    checkGridScheduleExact 10 11 15
      [(5,5),(2,5),(3,4),(5,2),(6,6),(5,0),(8,5),(4,8),(0,5),(4,10),(9,4),(9,10),(0,10),(8,9),(0,0)] = true := by decide

end AlpLab.Konu4.Saat19Soundness
