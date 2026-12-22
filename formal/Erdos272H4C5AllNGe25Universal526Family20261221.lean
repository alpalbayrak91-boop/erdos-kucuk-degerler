import Init

/-!
# Erdos Problem 272 — H4 Case III (c = 5) Universal All-N >= 25 Family (|G_N| = C(N,2) - 2, |F_N| = C(N,2) - 1)

**Task:** `FLEX-202612152246-C21F8D` / `IS-E272-A`
**Author:** Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
**Date:** 2026-12-21 | **Toolchain:** Pure-Init Lean 4.36.0 (no Mathlib, no `sorry`, no `native_decide`, no axioms)

## Explicit Scope Header
### Universal theorems proved WITHOUT `decide` (for all `N >= 25`):
1. `choose2_step` & `universal_family_cardinality`:
   For every `N >= 25`, `|X_N| = N - 6`, `|Y_N| = C(N - 1, 2) - 25`, `|Z_28| = 28` satisfy
   `|G_N| = C(N, 2) - 2` and `|F_N| = |{Q_N} U G_N| = C(N, 2) - 1`.
2. `ap_of_sorted_len_one_or_two`, `isStrictlySorted_filter`, `out_of_box_triple_inter_ap`, `pair_inter_ap`:
   Every strictly sorted 3-element set `y` containing `z = 13` and at least one element `x > 25`
   intersects every member `zc` of `univZ28` (each contained in `[1..25]` and containing `13`)
   in a strictly sorted list of length `1` or `2`, hence unconditionally in a non-empty AP.

### Finite `N = 25` core theorems proved WITH Lean kernel `decide`:
- `univ_z28_core_valid`: all 28 pure APs in `univZ28` (centered at `z = 13`, `C = [5, 7, 11, 17, 19]`)
  lie in `[1..25]`, contain `13`, intersect `Q_25` in a non-empty AP, and are pairwise AP-compatible.
- `univ_killed15_double_covered_in_z28`: all 15 killed non-AP triples lie in `[1..25]` and are covered
  by at least 2 members of `univZ28`.
- `univ_core_yrows_q1_valid` .. `univ_core_yrows_q4_valid`: all 251 surviving triples in `[1..25]`
  intersect `Q_25` and every member of `univZ28` in a non-empty AP.
-/

namespace Erdos272H4C5AllNGe25

def choose2 (n : Nat) : Nat := n * (n - 1) / 2

def rangeIcc (a b : Nat) : List Nat :=
  if b < a then [] else (List.range (b - a + 1)).map (fun k => a + k)

def natMember (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || natMember x ys

def interSorted (xs ys : List Nat) : List Nat :=
  xs.filter (fun x => natMember x ys)

def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && isStrictlySorted (b :: rest)

def isSortedNatAP : List Nat → Bool
  | [] => false
  | [_] => true
  | [a, b] => a < b
  | a :: b :: c :: rest =>
      let d := b - a
      (0 < d) && go d (b :: c :: rest)
where
  go (d : Nat) : List Nat → Bool
    | x :: y :: zs => (x < y) && (y - x == d) && go d (y :: zs)
    | _ => true

def isAPTripleWithZ (a b z : Nat) : Bool :=
  if z < a then (b - a == a - z)
  else if b < z then (z - b == b - a)
  else (b - z == z - a)

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insertSorted x ys

def sumLengths : List (List (List Nat)) → Nat
  | [] => 0
  | r :: rs => r.length + sumLengths rs

def allPairsInterAP : List (List Nat) → Bool
  | [] => true
  | s :: rest => rest.all (fun t => isSortedNatAP (interSorted s t)) && allPairsInterAP rest

-- ============================================================================
-- PART 1: Universal All-N >= 25 Cardinality & Out-of-Box AP Theorems (Zero `decide`)
-- ============================================================================

theorem choose2_step (n : Nat) (hn : 1 ≤ n) :
    choose2 n = choose2 (n - 1) + (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 1 + k - 1 = k := by omega
  unfold choose2
  rw [h1]
  have hprod : (1 + k) * k = k * (k - 1) + 2 * k := by
    cases k with
    | zero => rfl
    | succ m =>
      have hm : m + 1 - 1 = m := by omega
      rw [hm]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ, Nat.mul_succ]
      omega
  rw [hprod]
  omega

theorem universal_family_cardinality (N : Nat) (hN : 25 ≤ N) :
    let qLen := N - 6
    let xLen := qLen
    let yLen := choose2 (N - 1) - 10 - 15
    let zLen := 28
    xLen + yLen + zLen = choose2 N - 2 ∧
    1 + (xLen + yLen + zLen) = choose2 N - 1 := by
  have hstep := choose2_step N (by omega)
  have h24 : choose2 (N - 1) ≥ 276 := by
    have hge : 24 ≤ N - 1 := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge
    unfold choose2
    rw [hm]
    have hsub : 24 + m - 1 = 23 + m := by omega
    rw [hsub]
    have hmul : 24 * 23 ≤ (24 + m) * (23 + m) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  dsimp only
  omega

theorem ap_of_sorted_len_one_or_two (l : List Nat)
    (hs : isStrictlySorted l = true) (h1 : 1 ≤ l.length) (h2 : l.length ≤ 2) :
    isSortedNatAP l = true := by
  cases l with
  | nil => simp at h1
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      cases tail with
      | nil =>
        simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs
        simp [isSortedNatAP, hs.1]
      | cons c cs =>
        simp at h2

theorem all_lt_of_sorted_cons {a : Nat} {rest : List Nat}
    (hs : isStrictlySorted (a :: rest) = true) : ∀ x ∈ rest, a < x := by
  induction rest generalizing a with
  | nil => intro x hx; nomatch hx
  | cons b tail ih =>
    simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    intro x hx
    cases hx with
    | head => exact hs.1
    | tail _ hm => exact Nat.lt_trans hs.1 (ih hs.2 x hm)

theorem isStrictlySorted_cons_of_all_lt {a : Nat} {l : List Nat}
    (hall : ∀ x ∈ l, a < x) (hs : isStrictlySorted l = true) :
    isStrictlySorted (a :: l) = true := by
  cases l with
  | nil => rfl
  | cons b tail =>
    have hab : a < b := hall b (List.Mem.head tail)
    simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hab, hs⟩

theorem mem_of_mem_filter {α : Type} {p : α → Bool} {l : List α} {x : α}
    (h : x ∈ l.filter p) : x ∈ l := by
  induction l with
  | nil => nomatch h
  | cons a rest ih =>
    rw [List.filter_cons] at h
    cases hp : p a
    · rw [hp] at h
      exact List.Mem.tail a (ih h)
    · rw [hp] at h
      cases h with
      | head => exact List.Mem.head rest
      | tail _ hm => exact List.Mem.tail a (ih hm)

theorem isStrictlySorted_filter (p : Nat → Bool) :
    ∀ (l : List Nat), isStrictlySorted l = true → isStrictlySorted (l.filter p) = true
  | [], _ => rfl
  | [a], _ => by
    rw [List.filter_cons]
    cases p a <;> rfl
  | a :: b :: rest, hs => by
    have hall : ∀ x ∈ b :: rest, a < x := all_lt_of_sorted_cons hs
    have hs_tail : isStrictlySorted (b :: rest) = true := by
      simp only [isStrictlySorted, Bool.and_eq_true] at hs
      exact hs.2
    have ih := isStrictlySorted_filter p (b :: rest) hs_tail
    rw [List.filter_cons]
    cases p a
    · exact ih
    · exact isStrictlySorted_cons_of_all_lt
        (fun x hx => hall x (mem_of_mem_filter hx)) ih

theorem filter_len_le {α : Type} (p : α → Bool) :
    ∀ (l : List α), (l.filter p).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: rest => by
    rw [List.filter_cons]
    cases p a
    · exact Nat.le_trans (filter_len_le p rest) (Nat.le_succ _)
    · exact Nat.succ_le_succ (filter_len_le p rest)

theorem filter_len_lt_of_false {α : Type} (p : α → Bool) :
    ∀ (l : List α) (x : α), x ∈ l → p x = false → (l.filter p).length < l.length
  | [], _, hx, _ => nomatch hx
  | a :: rest, x, hx, hpx => by
    rw [List.filter_cons]
    cases hx with
    | head =>
      rw [hpx]
      exact Nat.lt_succ_of_le (filter_len_le p rest)
    | tail _ hmem =>
      have ih := filter_len_lt_of_false p rest x hmem hpx
      cases p a
      · exact Nat.lt_succ_of_lt ih
      · exact Nat.succ_lt_succ ih

theorem mem_filter_of_mem {α : Type} {p : α → Bool} {x : α} :
    ∀ (l : List α), x ∈ l → p x = true → x ∈ l.filter p
  | [], hx, _ => nomatch hx
  | a :: rest, hx, hpx => by
    rw [List.filter_cons]
    cases hx with
    | head =>
      rw [hpx]
      exact List.Mem.head _
    | tail _ hm =>
      cases p a
      · exact mem_filter_of_mem rest hm hpx
      · exact List.Mem.tail a (mem_filter_of_mem rest hm hpx)

theorem length_pos_of_mem {α : Type} {x : α} {l : List α} (h : x ∈ l) : 1 ≤ l.length := by
  cases l with
  | nil => nomatch h
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

theorem natMember_false_of_all_le {x M : Nat} (hgt : M < x) :
    ∀ (zc : List Nat), zc.all (fun v => decide (v ≤ M)) = true → natMember x zc = false
  | [], _ => rfl
  | v :: vs, hall => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hne : (x == v) = false := by
      simp only [beq_eq_false_iff_ne]
      omega
    simp only [natMember, hne, Bool.false_or]
    exact natMember_false_of_all_le hgt vs hall.2

theorem out_of_box_triple_inter_ap (y zc : List Nat) (x : Nat)
    (hsort : isStrictlySorted y = true)
    (hlen : y.length = 3)
    (hz_y : 13 ∈ y)
    (hz_zc : natMember 13 zc = true)
    (hx_y : x ∈ y)
    (hx_gt : 25 < x)
    (hzc_box : zc.all (fun v => decide (v ≤ 25)) = true) :
    isSortedNatAP (interSorted y zc) = true := by
  have hsorted_inter : isStrictlySorted (interSorted y zc) = true :=
    isStrictlySorted_filter (fun v => natMember v zc) y hsort
  have hmem13 : 13 ∈ interSorted y zc :=
    mem_filter_of_mem y hz_y hz_zc
  have hlen1 : 1 ≤ (interSorted y zc).length :=
    length_pos_of_mem hmem13
  have hfalse : natMember x zc = false :=
    natMember_false_of_all_le hx_gt zc hzc_box
  have hlt : (interSorted y zc).length < y.length :=
    filter_len_lt_of_false (fun v => natMember v zc) y x hx_y hfalse
  have hlen2 : (interSorted y zc).length ≤ 2 := by omega
  exact ap_of_sorted_len_one_or_two (interSorted y zc) hsorted_inter hlen1 hlen2

theorem pair_inter_ap (x s : List Nat)
    (hsort : isStrictlySorted x = true)
    (hlen : x.length ≤ 2)
    (hz_x : 13 ∈ x)
    (hz_s : natMember 13 s = true) :
    isSortedNatAP (interSorted x s) = true := by
  have hsorted_inter : isStrictlySorted (interSorted x s) = true :=
    isStrictlySorted_filter (fun v => natMember v s) x hsort
  have hmem13 : 13 ∈ interSorted x s :=
    mem_filter_of_mem x hz_x hz_s
  have hlen1 : 1 ≤ (interSorted x s).length :=
    length_pos_of_mem hmem13
  have hlen2 : (interSorted x s).length ≤ 2 :=
    Nat.le_trans (filter_len_le (fun v => natMember v s) x) hlen
  exact ap_of_sorted_len_one_or_two (interSorted x s) hsorted_inter hlen1 hlen2

-- ============================================================================
-- PART 2: Finite N = 25 Core Box (z = 13, C = [5, 7, 11, 17, 19])
-- ============================================================================

def coreN : Nat := 25
def coreZ : Nat := 13
def coreCAbs : List Nat := [5, 7, 11, 17, 19]
def coreQ25 : List Nat :=
  [1, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25]

def univZ28 : List (List Nat) :=
  [ [1, 7, 13, 19],
    [1, 7, 13, 19, 25],
    [5, 7, 9, 11, 13],
    [5, 7, 9, 11, 13, 15],
    [5, 7, 9, 11, 13, 15, 17],
    [5, 7, 9, 11, 13, 15, 17, 19],
    [5, 7, 9, 11, 13, 15, 17, 19, 21],
    [5, 9, 13, 17],
    [5, 9, 13, 17, 21],
    [7, 9, 11, 13],
    [7, 9, 11, 13, 15],
    [7, 9, 11, 13, 15, 17],
    [7, 9, 11, 13, 15, 17, 19],
    [7, 9, 11, 13, 15, 17, 19, 21],
    [7, 10, 13, 16],
    [7, 10, 13, 16, 19],
    [7, 13, 19, 25],
    [9, 11, 13, 15],
    [9, 11, 13, 15, 17],
    [9, 11, 13, 15, 17, 19],
    [9, 11, 13, 15, 17, 19, 21],
    [9, 13, 17, 21],
    [10, 13, 16, 19],
    [11, 13, 15, 17],
    [11, 13, 15, 17, 19],
    [11, 13, 15, 17, 19, 21],
    [13, 15, 17, 19],
    [13, 15, 17, 19, 21] ]

def univKilled15 : List (List Nat) :=
  [ [1, 13, 19],
    [5, 13, 15],
    [7, 9, 13],
    [7, 13, 15],
    [7, 13, 16],
    [7, 13, 21],
    [7, 13, 25],
    [9, 13, 15],
    [9, 13, 19],
    [9, 13, 21],
    [10, 13, 19],
    [11, 13, 21],
    [13, 15, 19],
    [13, 15, 21],
    [13, 19, 21] ]

def coreX25 : List (List Nat) :=
  coreQ25.map (fun q => insertSorted coreZ [q])

def buildCoreYRows25 : List Nat → List (List (List Nat))
  | [] => []
  | a :: rest =>
      let aInQ := natMember a coreQ25
      let row := rest.foldr (fun b acc =>
        if (!aInQ) && (!natMember b coreQ25) then acc
        else if isAPTripleWithZ a b coreZ then insertSorted coreZ [a, b] :: acc
        else if univZ28.any (fun zc => natMember a zc && natMember b zc) then acc
        else insertSorted coreZ [a, b] :: acc) []
      row :: buildCoreYRows25 rest

def corePtsNoZ25 : List Nat := (rangeIcc 1 coreN).filter (fun x => x != coreZ)

def coreYRows25 : List (List (List Nat)) := buildCoreYRows25 corePtsNoZ25

theorem core_n25_counts :
    coreQ25.length = 19 ∧
    coreX25.length = 19 ∧
    sumLengths coreYRows25 = 251 ∧
    univZ28.length = 28 ∧
    univKilled15.length = 15 ∧
    coreX25.length + sumLengths coreYRows25 + univZ28.length = 298 ∧
    1 + coreX25.length + sumLengths coreYRows25 + univZ28.length = 299 ∧
    choose2 25 - 2 = 298 ∧
    choose2 25 - 1 = 299 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem univ_z28_core_valid :
    univZ28.all (fun zc =>
      (4 <= zc.length) && isStrictlySorted zc &&
      isSortedNatAP zc &&
      zc.all (fun x => (1 <= x) && (x <= 25)) &&
      natMember coreZ zc &&
      isSortedNatAP (interSorted zc coreQ25)) = true ∧
    allPairsInterAP univZ28 = true := by
  decide

theorem univ_killed15_double_covered_in_z28 :
    univKilled15.all (fun kt =>
      (!isSortedNatAP kt) &&
      kt.all (fun x => (1 <= x) && (x <= 25)) &&
      (2 <= (univZ28.filter (fun zc => kt.all (fun v => natMember v zc))).length)) = true := by
  decide

theorem univ_core_x_and_q_valid :
    isStrictlySorted coreQ25 = true ∧
    coreQ25.all (fun v => (1 <= v) && (v <= 25) && (v != coreZ) && !natMember v coreCAbs) = true ∧
    coreX25.all (fun x =>
      (x.length == 2) && isStrictlySorted x &&
      x.all (fun v => (1 <= v) && (v <= 25)) &&
      natMember coreZ x &&
      isSortedNatAP (interSorted x coreQ25)) = true := by
  decide

theorem univ_core_yrows_q1_valid :
    (coreYRows25.take 6).all (fun row =>
      row.all (fun y =>
        (y.length == 3) && isStrictlySorted y &&
        y.all (fun x => (1 <= x) && (x <= 25)) &&
        natMember coreZ y &&
        isSortedNatAP (interSorted y coreQ25) &&
        univZ28.all (fun zc => isSortedNatAP (interSorted y zc)))) = true := by
  decide

theorem univ_core_yrows_q2_valid :
    ((coreYRows25.drop 6).take 6).all (fun row =>
      row.all (fun y =>
        (y.length == 3) && isStrictlySorted y &&
        y.all (fun x => (1 <= x) && (x <= 25)) &&
        natMember coreZ y &&
        isSortedNatAP (interSorted y coreQ25) &&
        univZ28.all (fun zc => isSortedNatAP (interSorted y zc)))) = true := by
  decide

theorem univ_core_yrows_q3_valid :
    ((coreYRows25.drop 12).take 6).all (fun row =>
      row.all (fun y =>
        (y.length == 3) && isStrictlySorted y &&
        y.all (fun x => (1 <= x) && (x <= 25)) &&
        natMember coreZ y &&
        isSortedNatAP (interSorted y coreQ25) &&
        univZ28.all (fun zc => isSortedNatAP (interSorted y zc)))) = true := by
  decide

theorem univ_core_yrows_q4_valid :
    (coreYRows25.drop 18).all (fun row =>
      row.all (fun y =>
        (y.length == 3) && isStrictlySorted y &&
        y.all (fun x => (1 <= x) && (x <= 25)) &&
        natMember coreZ y &&
        isSortedNatAP (interSorted y coreQ25) &&
        univZ28.all (fun zc => isSortedNatAP (interSorted y zc)))) = true := by
  decide

end Erdos272H4C5AllNGe25
