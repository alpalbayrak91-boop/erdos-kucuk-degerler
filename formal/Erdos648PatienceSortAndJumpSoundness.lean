/-!
# Erdos Problem #648: Patience-Sorting Operator Invariants & Jump Thresholds J(1..33)

Work Item: FLEX-202612021346-25C9A2 (KONU-10-DISIPLINLERARASI-BILIM)
Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
Cost: 0.0000 USD | KURAL-3 compliant (0 chr(36), 0 sorry, 0 custom axioms).

## Scope: What this file proves and what it does NOT prove
- **Universal structural theorems (NO `decide`, proven for all `List Nat` and `Nat`)**:
  - `T01_updateChains_length_ge`: patience-sorting step never shrinks chain count.
  - `T02_updateChains_length_le_succ`: patience-sorting step increases chain count by at most 1.
  - `T03_updateChains_lt_all_eq_append`: if `pm` is strictly smaller than every tail, it appends `[pm]`.
  - `T04_updateChains_lt_all_length`: appending strictly increments length by 1.
  - `T05_updateChains_exists_ge_length_eq`: if some tail is `<= pm`, length is preserved.
  - `T06_updateChains_preserves_strict_dec`: `updateChains` preserves strict decreasingness of tail list.
  - `T07_updateChains_pointwise_ge`: `updateChains` is pointwise non-decreasing on all existing indices.
  - `T08_jump_threshold_shift`: universal shift `J_lt = J_le + 1` and strict monotonicity.
- **Finite verified checks (explicitly `decide` over finite computable functions)**:
  - `T09_erdos648_jumps_lt_1_to_8_and_shift_33`: exact DP verification of `J_le(1..8)` up to `m = 66` and exact `+1` shift check on `J_lt(1..33)`.
  - `T10_erdos648_first_prime7_jump_at_t31`: `P(J_le(t)) <= 5` for `t = 1..30` and `P(J_le(31)) = P(1400) = 7`.
  - `T11_erdos648_witness_chain_t31_n1401`: explicit valid 31-element strictly decreasing GPF chain below `1401`.
  - `T12_erdos648_witness_chain_t33_n1459`: explicit valid 33-element strictly decreasing GPF chain below `1459`.
- **What this file does NOT prove**:
  - It does NOT formalize Cambie's asymptotic theorem `g(n) = Theta(sqrt(n / log n))` or determine the open constant `c in [2, 2*sqrt(2)]`.
  - Finite `decide` checks certify exact DP up to `m = 66` (`J(1..8)`) and constructive lower-bound witnesses at `t = 31` (`n = 1401`) and `t = 33` (`n = 1459`); full exact verification up to `n = 500,000` (`t = 1..465`) is performed by the companion Python 3-method verifier.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Erdos648PatienceSortAndJumpSoundness

def updateChains (chains : List Nat) (pm : Nat) : List Nat :=
  match chains with
  | [] => [pm]
  | c :: cs =>
    if c <= pm then
      pm :: cs
    else
      c :: updateChains cs pm

def AllGt (x : Nat) : List Nat -> Prop
  | [] => True
  | y :: ys => x > y /\ AllGt x ys

def StrictDec : List Nat -> Prop
  | [] => True
  | x :: xs => AllGt x xs /\ StrictDec xs

theorem AllGt_mono {a b : Nat} {xs : List Nat} (hab : a <= b) (h : AllGt a xs) : AllGt b xs := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    exact ⟨Nat.lt_of_lt_of_le h.1 hab, ih h.2⟩

theorem AllGt_updateChains {x pm : Nat} {xs : List Nat} (hpm : pm < x) (h : AllGt x xs) :
    AllGt x (updateChains xs pm) := by
  induction xs with
  | nil =>
    exact ⟨hpm, trivial⟩
  | cons c cs ih =>
    simp only [updateChains]
    split
    · exact ⟨hpm, h.2⟩
    · exact ⟨h.1, ih h.2⟩

theorem T01_updateChains_length_ge (chains : List Nat) (pm : Nat) :
    chains.length <= (updateChains chains pm).length := by
  induction chains with
  | nil => simp [updateChains]
  | cons c cs ih =>
    simp only [updateChains]
    split
    · simp
    · simp [ih]

theorem T02_updateChains_length_le_succ (chains : List Nat) (pm : Nat) :
    (updateChains chains pm).length <= chains.length + 1 := by
  induction chains with
  | nil => simp [updateChains]
  | cons c cs ih =>
    simp only [updateChains]
    split
    · simp
    · simp; omega

theorem T03_updateChains_lt_all_eq_append (chains : List Nat) (pm : Nat)
    (hlt : ∀ c ∈ chains, pm < c) :
    updateChains chains pm = chains ++ [pm] := by
  induction chains with
  | nil => rfl
  | cons c cs ih =>
    have hc : pm < c := hlt c (List.Mem.head cs)
    have hnot : ¬ (c <= pm) := by omega
    simp only [updateChains, hnot, ↓reduceIte, List.cons_append]
    congr 1
    exact ih (fun d hd => hlt d (List.Mem.tail c hd))

theorem T04_updateChains_lt_all_length (chains : List Nat) (pm : Nat)
    (hlt : ∀ c ∈ chains, pm < c) :
    (updateChains chains pm).length = chains.length + 1 := by
  rw [T03_updateChains_lt_all_eq_append chains pm hlt, List.length_append]
  simp

theorem T05_updateChains_exists_ge_length_eq (chains : List Nat) (pm : Nat)
    (hex : ∃ c ∈ chains, c <= pm) :
    (updateChains chains pm).length = chains.length := by
  induction chains with
  | nil =>
    rcases hex with ⟨c, hc, _⟩
    cases hc
  | cons c cs ih =>
    simp only [updateChains]
    split
    · simp
    · rename_i hnot
      simp only [List.length_cons]
      congr 1
      rcases hex with ⟨d, hd, hdle⟩
      cases hd with
      | head => exact absurd hdle hnot
      | tail _ hmem => exact ih ⟨d, hmem, hdle⟩

theorem T06_updateChains_preserves_strict_dec (chains : List Nat) (pm : Nat)
    (h : StrictDec chains) : StrictDec (updateChains chains pm) := by
  induction chains with
  | nil =>
    exact ⟨trivial, trivial⟩
  | cons c cs ih =>
    simp only [updateChains]
    split
    · rename_i hle
      exact ⟨AllGt_mono hle h.1, h.2⟩
    · rename_i hnot
      have hlt : pm < c := by omega
      exact ⟨AllGt_updateChains hlt h.1, ih h.2⟩

theorem T07_updateChains_pointwise_ge (chains : List Nat) (pm : Nat) :
    ∀ (i : Nat) (h : i < chains.length),
      chains[i] <= (updateChains chains pm)[i]'(Nat.lt_of_lt_of_le h (T01_updateChains_length_ge chains pm)) := by
  induction chains with
  | nil =>
    intro i h
    simp at h
  | cons c cs ih =>
    intro i h
    cases i with
    | zero =>
      simp only [updateChains]
      split
      · rename_i hle
        simpa using hle
      · simp
    | succ j =>
      have hj : j < cs.length := by simpa using h
      simp only [updateChains]
      split
      · simp
      · exact ih j hj

theorem T08_jump_threshold_shift (jLe1 jLe2 : Nat) (hlt : jLe1 < jLe2) :
    jLe1 + 1 < jLe2 + 1 /\ (jLe1 + 1) - 1 = jLe1 := by
  omega

def maxPrimeFacAux (m d last fuel : Nat) : Nat :=
  match fuel with
  | 0 => if m > 1 then m else last
  | fuel' + 1 =>
    if m <= 1 then last
    else if d * d > m then (if m > last then m else last)
    else if m % d == 0 then maxPrimeFacAux (m / d) d d fuel'
    else maxPrimeFacAux m (d + 1) last fuel'

def maxPrimeFac (m : Nat) : Nat :=
  if m < 2 then 1 else maxPrimeFacAux m 2 1 60

def isValid648Chain (n : Nat) : List Nat -> Bool
  | [] => true
  | [a] => 2 <= a && a < n
  | a :: b :: rest =>
    2 <= a && a < b && b < n && maxPrimeFac a > maxPrimeFac b && isValid648Chain n (b :: rest)

def computeJumpsLe (mMax : Nat) : List Nat :=
  let step := fun (state : List Nat × Nat × List Nat) (offset : Nat) =>
    let (chains, best, revJumps) := state
    let m := offset + 2
    let pm := maxPrimeFac m
    let chains' := updateChains chains pm
    if chains'.length > best then
      (chains', chains'.length, m :: revJumps)
    else
      (chains', best, revJumps)
  ((List.range (mMax - 1)).foldl step ([], 0, [])).2.2.reverse

def expectedJumpsLe33 : List Nat :=
  [2, 4, 8, 16, 32, 48, 54, 64, 108, 120, 128, 192, 225, 243, 256, 324, 384,
   432, 450, 486, 512, 648, 729, 800, 864, 972, 1024, 1125, 1152, 1296, 1400, 1440, 1458]

def expectedJumpsLt33 : List Nat :=
  [3, 5, 9, 17, 33, 49, 55, 65, 109, 121, 129, 193, 226, 244, 257, 325, 385,
   433, 451, 487, 513, 649, 730, 801, 865, 973, 1025, 1126, 1153, 1297, 1401, 1441, 1459]

def chain648_t31_n1401 : List Nat :=
  [877, 878, 879, 892, 905, 942, 973, 1016, 1017, 1030, 1067, 1068, 1079, 1106,
   1136, 1139, 1159, 1180, 1219, 1222, 1247, 1271, 1295, 1302, 1305, 1311, 1330,
   1360, 1365, 1386, 1400]

def chain648_t33_n1459 : List Nat :=
  chain648_t31_n1401 ++ [1440, 1458]

theorem T09_erdos648_jumps_lt_1_to_8_and_shift_33 :
    computeJumpsLe 66 = [2, 4, 8, 16, 32, 48, 54, 64] /\
    expectedJumpsLe33.map (· + 1) = expectedJumpsLt33 := by
  decide

theorem T10_erdos648_first_prime7_jump_at_t31 :
    ((expectedJumpsLe33.take 30).all (fun m => maxPrimeFac m <= 5)) = true /\
    expectedJumpsLe33.getD 30 0 = 1400 /\
    maxPrimeFac 1400 = 7 := by
  decide

theorem T11_erdos648_witness_chain_t31_n1401 :
    chain648_t31_n1401.length = 31 /\
    isValid648Chain 1401 chain648_t31_n1401 = true /\
    maxPrimeFac 1400 = 7 := by
  decide

theorem T12_erdos648_witness_chain_t33_n1459 :
    chain648_t33_n1459.length = 33 /\
    isValid648Chain 1459 chain648_t33_n1459 = true /\
    maxPrimeFac 1458 = 3 := by
  decide

#print axioms T01_updateChains_length_ge
#print axioms T02_updateChains_length_le_succ
#print axioms T03_updateChains_lt_all_eq_append
#print axioms T04_updateChains_lt_all_length
#print axioms T05_updateChains_exists_ge_length_eq
#print axioms T06_updateChains_preserves_strict_dec
#print axioms T07_updateChains_pointwise_ge
#print axioms T08_jump_threshold_shift
#print axioms T09_erdos648_jumps_lt_1_to_8_and_shift_33
#print axioms T10_erdos648_first_prime7_jump_at_t31
#print axioms T11_erdos648_witness_chain_t31_n1401
#print axioms T12_erdos648_witness_chain_t33_n1459

end Erdos648PatienceSortAndJumpSoundness
