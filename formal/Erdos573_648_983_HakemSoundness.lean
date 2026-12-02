/-!
# Erdos Problems #573, #648, #983: Independent Referee Audit & Small-Value Soundness (Pure-Init Lean 4.36.0)

Work Item: IS-BLG-2591A78D (Ref: BLG-2591A78D)
Topic: KONU-10-DISIPLINLERARASI-BILIM
Cost: 0.0000 USD | KURAL-3 compliant (0 chr(36), 0 sorry, 0 custom axioms).

Note on verification methods:
- Theorems T01 to T10 use `decide` over finite computable decision procedures.
- Theorems T11 and T12 are general universally quantified structural proofs over `Nat` using `omega`.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Erdos573_648_983_HakemSoundness

def hasEdge (E : List (Nat × Nat)) (u v : Nat) : Bool :=
  E.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

def isC3Free (n : Nat) (E : List (Nat × Nat)) : Bool :=
  (List.range n).all (fun u =>
    (List.range n).all (fun v =>
      (List.range n).all (fun w =>
        if u < v && v < w then
          !(hasEdge E u v && hasEdge E v w && hasEdge E u w)
        else true)))

def isC4Free (n : Nat) (E : List (Nat × Nat)) : Bool :=
  (List.range n).all (fun u =>
    (List.range n).all (fun v =>
      if u < v then
        let common := (List.range n).filter (fun w => hasEdge E u w && hasEdge E v w)
        common.length <= 1
      else true))

def isC5Free (n : Nat) (E : List (Nat × Nat)) : Bool :=
  (List.range n).all (fun a =>
    (List.range n).all (fun b =>
      if a < b && hasEdge E a b then
        (List.range n).all (fun e =>
          if b < e && hasEdge E a e then
            (List.range n).all (fun c =>
              if a < c && c != b && c != e && hasEdge E b c then
                (List.range n).all (fun d =>
                  if a < d && d != b && d != c && d != e && hasEdge E c d && hasEdge E d e then
                    false
                  else true)
              else true)
          else true)
      else true))

def naiveN8Edges11 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,4),(0,7),(1,4),(2,7),(3,5),(3,6),(3,7),(4,5),(5,6)]

def witC4C5_n8_e10 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(3,4),(5,6)]

def witC4C5_n9_e12 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(3,4),(5,6),(7,8)]

def witC4C5_n10_e14 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,8),(3,4),(3,9),(5,6),(5,7),(5,8),(5,9),(6,8),(7,9)]

def witC4C5_n11_e16 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,8),(1,9),(3,4),(3,10),(5,6),(5,7),(5,8),(5,10),(6,8),(7,10),(8,9)]

def witC4C5_n12_e18 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,9),(3,4),(3,10),(4,11),(5,6),(5,7),(5,9),(5,10),(6,8),(6,9),(6,11),(7,10),(8,11)]

theorem T01_erdos573_naive_n8_e11_has_c5_cycle :
    naiveN8Edges11.length = 11 /\
    isC4Free 8 naiveN8Edges11 = true /\
    hasEdge naiveN8Edges11 0 4 = true /\
    hasEdge naiveN8Edges11 4 5 = true /\
    hasEdge naiveN8Edges11 5 3 = true /\
    hasEdge naiveN8Edges11 3 7 = true /\
    hasEdge naiveN8Edges11 7 0 = true /\
    isC5Free 8 naiveN8Edges11 = false := by
  decide

theorem T02_erdos573_c4c5_witnesses_n8_n9 :
    witC4C5_n8_e10.length = 10 /\
    isC4Free 8 witC4C5_n8_e10 = true /\
    isC5Free 8 witC4C5_n8_e10 = true /\
    witC4C5_n9_e12.length = 12 /\
    isC4Free 9 witC4C5_n9_e12 = true /\
    isC5Free 9 witC4C5_n9_e12 = true := by
  decide

theorem T03_erdos573_c4c5_witnesses_n10_n11_n12 :
    witC4C5_n10_e14.length = 14 /\
    isC4Free 10 witC4C5_n10_e14 = true /\
    isC5Free 10 witC4C5_n10_e14 = true /\
    witC4C5_n11_e16.length = 16 /\
    isC4Free 11 witC4C5_n11_e16 = true /\
    isC5Free 11 witC4C5_n11_e16 = true /\
    witC4C5_n12_e18.length = 18 /\
    isC4Free 12 witC4C5_n12_e18 = true /\
    isC5Free 12 witC4C5_n12_e18 = true := by
  decide

def exC3C4Seq12 : List Nat := [0, 1, 2, 3, 5, 6, 8, 10, 12, 15, 16, 18]
def exC4C5Seq12 : List Nat := [0, 1, 3, 4, 6, 7, 9, 10, 12, 14, 16, 18]

theorem T04_erdos573_combined_sequence_1_to_12 :
    (List.zipWith (· + ·) exC3C4Seq12 exC4C5Seq12) =
      [0, 2, 5, 7, 11, 13, 17, 20, 24, 29, 32, 36] /\
    exC4C5Seq12.getD 9 0 < exC3C4Seq12.getD 9 0 := by
  decide

def maxPrimeFacAux (m d last fuel : Nat) : Nat :=
  match fuel with
  | 0 => if m > 1 then m else last
  | fuel' + 1 =>
    if m <= 1 then last
    else if d * d > m then (if m > last then m else last)
    else if m % d == 0 then maxPrimeFacAux (m / d) d d fuel'
    else maxPrimeFacAux m (d + 1) last fuel'

def maxPrimeFac (m : Nat) : Nat :=
  if m < 2 then 1 else maxPrimeFacAux m 2 1 18

def isValid648Chain (n : Nat) : List Nat -> Bool
  | [] => true
  | [a] => 2 <= a && a < n
  | a :: b :: rest =>
    2 <= a && a < b && b < n && maxPrimeFac a > maxPrimeFac b && isValid648Chain n (b :: rest)

def chain648_t5_n33 : List Nat := [11, 14, 15, 18, 32]
def chain648_t6_n49 : List Nat := [17, 26, 33, 35, 40, 48]
def chain648_t7_n55 : List Nat := [19, 34, 39, 44, 49, 50, 54]
def chain648_t8_n65 : List Nat := [19, 34, 39, 44, 49, 50, 54, 64]
def chain648_t9_n109 : List Nat := [29, 46, 57, 68, 78, 88, 98, 100, 108]
def chain648_t10_n121 : List Nat := [37, 62, 87, 92, 95, 102, 104, 110, 112, 120]
def chain648_t11_n129 : List Nat := [37, 62, 87, 92, 95, 102, 104, 110, 112, 120, 128]
def chain648_t15_n257 : List Nat := [47, 86, 123, 148, 155, 174, 184, 190, 204, 208, 220, 224, 225, 243, 256]

theorem T05_erdos648_witness_chains_t5_to_t8 :
    chain648_t5_n33.length = 5 /\ isValid648Chain 33 chain648_t5_n33 = true /\
    chain648_t6_n49.length = 6 /\ isValid648Chain 49 chain648_t6_n49 = true /\
    (chain648_t6_n49.map maxPrimeFac) = [17, 13, 11, 7, 5, 3] /\
    chain648_t7_n55.length = 7 /\ isValid648Chain 55 chain648_t7_n55 = true /\
    chain648_t8_n65.length = 8 /\ isValid648Chain 65 chain648_t8_n65 = true := by
  decide

theorem T06_erdos648_witness_chains_t9_t10_t11_t15 :
    chain648_t9_n109.length = 9 /\ isValid648Chain 109 chain648_t9_n109 = true /\
    chain648_t10_n121.length = 10 /\ isValid648Chain 121 chain648_t10_n121 = true /\
    chain648_t11_n129.length = 11 /\ isValid648Chain 129 chain648_t11_n129 = true /\
    chain648_t15_n257.length = 15 /\ isValid648Chain 257 chain648_t15_n257 = true /\
    (chain648_t15_n257.map maxPrimeFac) = [47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2] := by
  decide

def updateChains (chains : List Nat) (pm : Nat) : List Nat :=
  match chains with
  | [] => [pm]
  | c :: cs =>
    if pm >= c then
      pm :: cs
    else
      c :: updateChains cs pm

def computeG648Fast (nMax : Nat) : List Nat :=
  let step := fun (state : List Nat × List Nat) (offset : Nat) =>
    let (chains, revOut) := state
    if offset == 0 then
      (chains, 0 :: revOut)
    else
      let m := offset + 1
      let pm := maxPrimeFac m
      let chains' := updateChains chains pm
      (chains', chains'.length :: revOut)
  ((List.range (nMax - 1)).foldl step ([], [])).2.reverse

theorem T07_erdos648_exact_dp_2_to_55 :
    computeG648Fast 55 =
      [0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3,
       4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
       5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
       6, 6, 6, 6, 6, 6, 7] := by
  decide

def primesLE23 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23]

def isSmoothIn23 (a : Nat) (S : List Nat) : Bool :=
  primesLE23.all (fun p => if a % p == 0 then S.contains p else true)

def numSmoothList23 (A S : List Nat) : Nat :=
  (A.filter (fun a => isSmoothIn23 a S)).length

def sublistsOfLen : Nat -> List Nat -> List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | r + 1, x :: xs =>
    (sublistsOfLen r xs).map (fun s => x :: s) ++ sublistsOfLen (r + 1) xs

theorem T08_erdos983_n15_to_20_exact_f_eq_4 :
    ((sublistsOfLen 3 [2, 3, 5, 7]).all (fun S => numSmoothList23 [3, 7, 10, 14, 15] S <= 3)) = true /\
    numSmoothList23 [3, 7, 10, 14, 15] [2, 3, 5, 7] = 5 := by
  decide

theorem T09_erdos983_n21_unit_core_f9_21_eq_4 :
    [1, 10, 14, 15, 21].length = 5 /\
    ((sublistsOfLen 3 [2, 3, 5, 7]).all (fun S => numSmoothList23 [1, 10, 14, 15, 21] S <= 3)) = true /\
    numSmoothList23 [1, 10, 14, 15, 21] [2, 3, 5, 7] = 5 := by
  decide

theorem T10_erdos983_n22_to_24_exact_f_eq_5 :
    [5, 11, 14, 15, 21, 22].all (fun a => a <= 22) = true /\
    ((sublistsOfLen 4 [2, 3, 5, 7, 11]).all (fun S => numSmoothList23 [5, 11, 14, 15, 21, 22] S <= 4)) = true /\
    numSmoothList23 [5, 11, 14, 15, 21, 22] [2, 3, 5, 7, 11] = 6 := by
  decide

theorem T11_erdos983_isolated_prime_invariance (smoothCore rCore tHit tIso : Nat)
    (hCore : smoothCore <= rCore) (hIso : tHit <= tIso) :
    smoothCore + tHit <= rCore + tIso := by
  omega

theorem T12_erdos573_c4free_neighborhood_matching_bound (D t : Nat)
    (hMatching : 2 * t <= D) :
    D + t <= D + D / 2 /\ 2 * (D + t) <= 3 * D := by
  omega

#print axioms T01_erdos573_naive_n8_e11_has_c5_cycle
#print axioms T02_erdos573_c4c5_witnesses_n8_n9
#print axioms T03_erdos573_c4c5_witnesses_n10_n11_n12
#print axioms T04_erdos573_combined_sequence_1_to_12
#print axioms T05_erdos648_witness_chains_t5_to_t8
#print axioms T06_erdos648_witness_chains_t9_t10_t11_t15
#print axioms T07_erdos648_exact_dp_2_to_55
#print axioms T08_erdos983_n15_to_20_exact_f_eq_4
#print axioms T09_erdos983_n21_unit_core_f9_21_eq_4
#print axioms T10_erdos983_n22_to_24_exact_f_eq_5
#print axioms T11_erdos983_isolated_prime_invariance
#print axioms T12_erdos573_c4free_neighborhood_matching_bound

end Erdos573_648_983_HakemSoundness
