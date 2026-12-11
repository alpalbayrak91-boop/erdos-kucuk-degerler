/-!
# Erdos Problem #36 — Motzkin-Ralston-Selfridge (1956) 2/5 Upper Bound
Pure-Init Lean 4 (no sorry, no Mathlib dependency).

What this file proves:
- `baseA_count`, `baseB_count`, `overlapBase_le_six`: Explicit 15/15 partition `(baseA, baseB)`
  of `{0..29}` (`{1..30}` 1-indexed) with `overlapBase d <= 6` for every `d : Int`.
  (Finite base checks `baseA_count`, `baseB_count`, `overlapBase_le_six_window` use `by decide`.)
- `overlapBlow_le`: Universal blow-up theorem: for all `k >= 1` and all `d : Int`,
  the `k`-blowup partition of `{0..30*k-1}` has overlap `<= 6 * k`.
- `erdos_36_mrs_1956_universal`: For EVERY `N : Nat`, there exists a balanced partition
  `(A, B)` of `{1, ..., 2*N}` (`A.length = N`, `B.length = N`, disjoint, union covers `{1..2*N}`)
  such that for ALL `d : Int`, `5 * overlap A B d <= 2 * N + 150`.
What this file does not prove:
- Mathlib `Filter.limsup` bridge to `FormalConjectures/ErdosProblems/36.lean`.
-/

namespace Erdos36MRS1956

def baseList : List Nat :=
  [0, 1, 2, 3, 5, 6, 9, 16, 18, 23, 24, 26, 27, 28, 29]

def baseA (i : Nat) : Bool :=
  i < 30 && baseList.contains i

def baseB (i : Nat) : Bool :=
  i < 30 && !baseList.contains i

theorem baseA_count : ((List.range 30).filter baseA).length = 15 := by decide
theorem baseB_count : ((List.range 30).filter baseB).length = 15 := by decide

def overlapBase (d : Int) : Nat :=
  ((List.range 30).filter (fun i =>
    baseA i &&
    let j : Int := (i : Int) - d
    0 ≤ j && j < 30 && baseB j.toNat)).length

theorem overlapBase_le_six_window : ∀ k : Fin 61,
    overlapBase ((k.val : Int) - 30) ≤ 6 := by decide

theorem overlapBase_le_six (d : Int) : overlapBase d ≤ 6 := by
  by_cases hlo : d < -30
  · have hzero : overlapBase d = 0 := by
      unfold overlapBase
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      · intro i hi
        simp only [List.mem_range] at hi
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
    omega
  by_cases hhi : d > 30
  · have hzero : overlapBase d = 0 := by
      unfold overlapBase
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      · intro i hi
        simp only [List.mem_range] at hi
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
    omega
  · have hge : -30 ≤ d := by omega
    have hle : d ≤ 30 := by omega
    have hk_lt : (d + 30).toNat < 61 := by omega
    have h := overlapBase_le_six_window ⟨(d + 30).toNat, hk_lt⟩
    have hd_eq : (( (d + 30).toNat : Int ) - 30) = d := by omega
    rw [hd_eq] at h
    exact h

section Blowup

def pairList (a b : Nat) : List (Nat × Nat) :=
  (List.range a).flatMap (fun i => (List.range b).map (fun s => (i, s)))

theorem filter_pairList_length (a b : Nat) (P : Nat → Bool) (Q : Nat → Bool) :
    ((pairList a b).filter (fun p => P p.1 && Q p.2)).length =
    ((List.range a).filter P).length * ((List.range b).filter Q).length := by
  unfold pairList
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filter_append,
        List.length_append, ih, List.filter_append, List.length_append, Nat.add_mul]
    congr 1
    by_cases hpa : P a = true
    · have h1 : ((List.range b).map (fun s => (a, s))).filter (fun p => P p.1 && Q p.2) =
          ((List.range b).filter Q).map (fun s => (a, s)) := by
        induction (List.range b) with
        | nil => simp
        | cons s ss iss =>
          simp only [List.map_cons, List.filter_cons, hpa, Bool.true_and]
          cases hqs : Q s <;> simp [iss]
      rw [h1, List.length_map]
      simp [hpa]
    · have hpa' : P a = false := Bool.eq_false_iff.mpr hpa
      have h1 : ((List.range b).map (fun s => (a, s))).filter (fun p => P p.1 && Q p.2) = [] := by
        induction (List.range b) with
        | nil => simp
        | cons s ss iss => simp [hpa', iss]
      rw [h1]
      simp [hpa']

theorem filter_length_le_add {α : Type} (l : List α) (P Q : α → Bool) :
    (l.filter (fun x => P x || Q x)).length ≤ (l.filter P).length + (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hP : P x <;> cases hQ : Q x <;> simp [hP, hQ] <;> omega

def blowA (k x : Nat) : Bool :=
  x < 30 * k && baseA (x / k)

def blowB (k x : Nat) : Bool :=
  x < 30 * k && baseB (x / k)

theorem range_mul_eq_map_pairList (a k : Nat) :
    List.range (a * k) = (pairList a k).map (fun p => p.1 * k + p.2) := by
  unfold pairList
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, List.range_add, ih, List.range_succ, List.flatMap_append,
        List.flatMap_singleton, List.map_append, List.map_map]
    rfl

theorem filter_map_length {α β : Type} (l : List α) (f : α → β) (P : β → Bool) :
    ((l.map f).filter P).length = (l.filter (fun x => P (f x))).length := by
  rw [List.filter_map, List.length_map]
  rfl

theorem filter_congr_mem {α : Type} (l : List α) (P Q : α → Bool)
    (h : ∀ x ∈ l, P x = Q x) : l.filter P = l.filter Q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem blowA_count (k : Nat) (hk : k ≥ 1) :
    ((List.range (30 * k)).filter (blowA k)).length = 15 * k := by
  rw [range_mul_eq_map_pairList, filter_map_length]
  have hcongr : (pairList 30 k).filter (fun p => blowA k (p.1 * k + p.2)) =
      (pairList 30 k).filter (fun p => baseA p.1 && true) := by
    apply filter_congr_mem
    intro p hp
    simp only [pairList, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨i, hi', s, hs', rfl⟩
    have hlt : i * k + s < 30 * k := by
      have h1 : i * k + s < i * k + k := Nat.add_lt_add_left hs' _
      have h2 : (i + 1) * k ≤ 30 * k := Nat.mul_le_mul_right k hi'
      rw [Nat.succ_mul] at h2
      omega
    have hdiv : (i * k + s) / k = i := by
      rw [Nat.mul_comm i k, Nat.mul_add_div (by omega : k > 0), Nat.div_eq_of_lt hs', Nat.add_zero]
    simp [blowA, hlt, hdiv]
  rw [hcongr, filter_pairList_length 30 k baseA (fun _ => true), baseA_count]
  have htr : ((List.range k).filter (fun _ => true)).length = k := by
    rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.length_range]
  rw [htr]

theorem blowB_count (k : Nat) (hk : k ≥ 1) :
    ((List.range (30 * k)).filter (blowB k)).length = 15 * k := by
  rw [range_mul_eq_map_pairList, filter_map_length]
  have hcongr : (pairList 30 k).filter (fun p => blowB k (p.1 * k + p.2)) =
      (pairList 30 k).filter (fun p => baseB p.1 && true) := by
    apply filter_congr_mem
    intro p hp
    simp only [pairList, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨i, hi', s, hs', rfl⟩
    have hlt : i * k + s < 30 * k := by
      have h1 : i * k + s < i * k + k := Nat.add_lt_add_left hs' _
      have h2 : (i + 1) * k ≤ 30 * k := Nat.mul_le_mul_right k hi'
      rw [Nat.succ_mul] at h2
      omega
    have hdiv : (i * k + s) / k = i := by
      rw [Nat.mul_comm i k, Nat.mul_add_div (by omega : k > 0), Nat.div_eq_of_lt hs', Nat.add_zero]
    simp [blowB, hlt, hdiv]
  rw [hcongr, filter_pairList_length 30 k baseB (fun _ => true), baseB_count]
  have htr : ((List.range k).filter (fun _ => true)).length = k := by
    rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.length_range]
  rw [htr]

def overlapBlow (k : Nat) (d : Int) : Nat :=
  ((List.range (30 * k)).filter (fun x =>
    blowA k x &&
    let y : Int := (x : Int) - d
    0 ≤ y && y < (30 * k : Int) && blowB k y.toNat)).length

theorem overlapBlow_le (k : Nat) (hk : k ≥ 1) (d : Int) :
    overlapBlow k d ≤ 6 * k := by
  let q : Int := d / (k : Int)
  let r : Nat := (d % (k : Int)).toNat
  have hk_int : (k : Int) > 0 := by omega
  have hr_lt : r < k := by
    have h1 := Int.emod_lt_of_pos d hk_int
    have h2 := Int.emod_nonneg d (by omega : (k : Int) ≠ 0)
    dsimp only [r]
    omega
  have hd_eq : d = q * (k : Int) + (r : Int) := by
    have h1 := Int.ediv_mul_add_emod d (k : Int)
    have h2 := Int.emod_nonneg d (by omega : (k : Int) ≠ 0)
    dsimp only [q, r] at *
    omega
  unfold overlapBlow
  rw [range_mul_eq_map_pairList, filter_map_length]
  let P1 : Nat × Nat → Bool := fun p =>
    (baseA p.1 && decide (0 ≤ (p.1 : Int) - q) && decide ((p.1 : Int) - q < 30) &&
      baseB ((p.1 : Int) - q).toNat) && decide (r ≤ p.2)
  let P2 : Nat × Nat → Bool := fun p =>
    (baseA p.1 && decide (0 ≤ (p.1 : Int) - (q + 1)) && decide ((p.1 : Int) - (q + 1) < 30) &&
      baseB ((p.1 : Int) - (q + 1)).toNat) && decide (p.2 < r)
  have hcongr : (pairList 30 k).filter (fun p =>
      blowA k (p.1 * k + p.2) &&
      (decide (0 ≤ ((p.1 * k + p.2 : Nat) : Int) - d) && decide (((p.1 * k + p.2 : Nat) : Int) - d < (30 * k : Int)) &&
       blowB k (((p.1 * k + p.2 : Nat) : Int) - d).toNat)) =
      (pairList 30 k).filter (fun p => P1 p || P2 p) := by
    apply filter_congr_mem
    intro p hp
    simp only [pairList, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨i, hi', s, hs', rfl⟩
    have hlt : i * k + s < 30 * k := by
      have h1 : i * k + s < i * k + k := Nat.add_lt_add_left hs' _
      have h2 : (i + 1) * k ≤ 30 * k := Nat.mul_le_mul_right k hi'
      rw [Nat.succ_mul] at h2
      omega
    have hdiv : (i * k + s) / k = i := by
      rw [Nat.mul_comm i k, Nat.mul_add_div (by omega : k > 0), Nat.div_eq_of_lt hs', Nat.add_zero]
    have hblowA : blowA k (i * k + s) = baseA i := by simp [blowA, hlt, hdiv]
    by_cases hrs : r ≤ s
    · have hsub : ((i * k + s : Nat) : Int) - d = ((i : Int) - q) * (k : Int) + ((s - r : Nat) : Int) := by
        rw [hd_eq, Int.sub_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_sub hrs]
        omega
      have hP2_false : P2 (i, s) = false := by
        simp [P2, show ¬ (s < r) by omega]
      simp only [hblowA, hP2_false, Bool.or_false]
      by_cases hj : 0 ≤ (i : Int) - q ∧ (i : Int) - q < 30
      · have hy_nonneg : 0 ≤ ((i * k + s : Nat) : Int) - d := by
          rw [hsub]
          have : 0 ≤ ((i : Int) - q) * (k : Int) := Int.mul_nonneg hj.1 (by omega)
          omega
        have hy_lt : ((i * k + s : Nat) : Int) - d < (30 * k : Int) := by
          rw [hsub]
          have h1 : ((i : Int) - q) ≤ 29 := by omega
          have h2 : ((i : Int) - q) * (k : Int) ≤ 29 * (k : Int) := Int.mul_le_mul_of_nonneg_right h1 (by omega)
          omega
        have hy_nat : (((i * k + s : Nat) : Int) - d).toNat = ((i : Int) - q).toNat * k + (s - r) := by
          have h1 : (((i : Int) - q).toNat : Int) = (i : Int) - q := Int.toNat_of_nonneg hj.1
          have h2 : ((((i * k + s : Nat) : Int) - d).toNat : Int) = ((i * k + s : Nat) : Int) - d := Int.toNat_of_nonneg hy_nonneg
          have h3 : ((((i : Int) - q).toNat * k + (s - r) : Nat) : Int) = ((i : Int) - q) * (k : Int) + ((s - r : Nat) : Int) := by
            rw [Int.natCast_add, Int.natCast_mul, h1]
          have h4 : (((((i * k + s : Nat) : Int) - d).toNat : Int)) = (((((i : Int) - q).toNat * k + (s - r) : Nat) : Int)) := by rw [h2, hsub, h3]
          exact Int.ofNat.inj h4
        have hy_div : (((i * k + s : Nat) : Int) - d).toNat / k = ((i : Int) - q).toNat := by
          rw [hy_nat, Nat.mul_comm, Nat.mul_add_div (by omega : k > 0), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hy_lt_nat : (((i * k + s : Nat) : Int) - d).toNat < 30 * k := by omega
        simp only [P1, hrs, hj.1, hj.2, hy_nonneg, hy_lt, blowB, hy_lt_nat, hy_div, decide_true, Bool.and_true, Bool.true_and]
      · have hnot : ¬ (0 ≤ ((i * k + s : Nat) : Int) - d ∧ ((i * k + s : Nat) : Int) - d < (30 * k : Int)) := by
          rw [hsub]
          intro ⟨h1, h2⟩
          apply hj
          constructor
          · by_cases hneg : 0 ≤ (i : Int) - q
            · exact hneg
            · have hle1 : (i : Int) - q ≤ -1 := by omega
              have hmul : ((i : Int) - q) * (k : Int) ≤ -(k : Int) := by
                have := Int.mul_le_mul_of_nonneg_right hle1 (by omega : (0 : Int) ≤ k)
                omega
              omega
          · by_cases hlt30 : (i : Int) - q < 30
            · exact hlt30
            · have hge : (i : Int) - q ≥ 30 := by omega
              have hmul : ((i : Int) - q) * (k : Int) ≥ 30 * (k : Int) := by
                have := Int.mul_le_mul_of_nonneg_right hge (by omega : (0 : Int) ≤ k)
                omega
              omega
        have hP1_false : P1 (i, s) = false := by
          by_cases h0 : 0 ≤ (i : Int) - q
          · have h2 : ¬ ((i : Int) - q < 30) := fun h => hj ⟨h0, h⟩
            simp only [P1, h0, h2, decide_true, decide_false, Bool.and_false, Bool.false_and, Bool.and_true]
          · simp only [P1, h0, decide_false, Bool.and_false, Bool.false_and]
        rw [hP1_false]
        by_cases h0 : 0 ≤ ((i * k + s : Nat) : Int) - d
        · have h2 : ¬ (((i * k + s : Nat) : Int) - d < (30 * k : Int)) := fun hx => hnot ⟨h0, hx⟩
          simp only [h0, h2, decide_true, decide_false, Bool.and_false, Bool.false_and]
        · simp only [h0, decide_false, Bool.and_false, Bool.false_and]
    · have hsr : s < r := by omega
      have hsub : ((i * k + s : Nat) : Int) - d = ((i : Int) - (q + 1)) * (k : Int) + ((k + s - r : Nat) : Int) := by
        rw [hd_eq, Int.sub_mul, Int.add_mul, Int.one_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_sub (by omega : r ≤ k + s), Int.natCast_add]
        omega
      have hP1_false : P1 (i, s) = false := by simp [P1, hrs]
      simp only [hblowA, hP1_false, Bool.false_or]
      by_cases hj : 0 ≤ (i : Int) - (q + 1) ∧ (i : Int) - (q + 1) < 30
      · have hy_nonneg : 0 ≤ ((i * k + s : Nat) : Int) - d := by
          rw [hsub]
          have : 0 ≤ ((i : Int) - (q + 1)) * (k : Int) := Int.mul_nonneg hj.1 (by omega)
          omega
        have hy_lt : ((i * k + s : Nat) : Int) - d < (30 * k : Int) := by
          rw [hsub]
          have h1 : ((i : Int) - (q + 1)) ≤ 29 := by omega
          have h2 : ((i : Int) - (q + 1)) * (k : Int) ≤ 29 * (k : Int) := Int.mul_le_mul_of_nonneg_right h1 (by omega)
          omega
        have hy_nat : (((i * k + s : Nat) : Int) - d).toNat = ((i : Int) - (q + 1)).toNat * k + (k + s - r) := by
          have h1 : (((i : Int) - (q + 1)).toNat : Int) = (i : Int) - (q + 1) := Int.toNat_of_nonneg hj.1
          have h2 : ((((i * k + s : Nat) : Int) - d).toNat : Int) = ((i * k + s : Nat) : Int) - d := Int.toNat_of_nonneg hy_nonneg
          have h3 : ((((i : Int) - (q + 1)).toNat * k + (k + s - r) : Nat) : Int) = ((i : Int) - (q + 1)) * (k : Int) + ((k + s - r : Nat) : Int) := by
            rw [Int.natCast_add, Int.natCast_mul, h1]
          have h4 : (((((i * k + s : Nat) : Int) - d).toNat : Int)) = (((((i : Int) - (q + 1)).toNat * k + (k + s - r) : Nat) : Int)) := by rw [h2, hsub, h3]
          exact Int.ofNat.inj h4
        have hy_div : (((i * k + s : Nat) : Int) - d).toNat / k = ((i : Int) - (q + 1)).toNat := by
          rw [hy_nat, Nat.mul_comm, Nat.mul_add_div (by omega : k > 0), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hy_lt_nat : (((i * k + s : Nat) : Int) - d).toNat < 30 * k := by omega
        simp only [P2, hsr, hj.1, hj.2, hy_nonneg, hy_lt, blowB, hy_lt_nat, hy_div, decide_true, Bool.and_true, Bool.true_and]
      · have hnot : ¬ (0 ≤ ((i * k + s : Nat) : Int) - d ∧ ((i * k + s : Nat) : Int) - d < (30 * k : Int)) := by
          rw [hsub]
          intro ⟨h1, h2⟩
          apply hj
          constructor
          · by_cases hneg : 0 ≤ (i : Int) - (q + 1)
            · exact hneg
            · have hle1 : (i : Int) - (q + 1) ≤ -1 := by omega
              have hmul : ((i : Int) - (q + 1)) * (k : Int) ≤ -(k : Int) := by
                have := Int.mul_le_mul_of_nonneg_right hle1 (by omega : (0 : Int) ≤ k)
                omega
              omega
          · by_cases hlt30 : (i : Int) - (q + 1) < 30
            · exact hlt30
            · have hge : (i : Int) - (q + 1) ≥ 30 := by omega
              have hmul : ((i : Int) - (q + 1)) * (k : Int) ≥ 30 * (k : Int) := by
                have := Int.mul_le_mul_of_nonneg_right hge (by omega : (0 : Int) ≤ k)
                omega
              omega
        have hP2_false : P2 (i, s) = false := by
          by_cases h0 : 0 ≤ (i : Int) - (q + 1)
          · have h2 : ¬ ((i : Int) - (q + 1) < 30) := fun h => hj ⟨h0, h⟩
            simp only [P2, h0, h2, decide_true, decide_false, Bool.and_false, Bool.false_and, Bool.and_true]
          · simp only [P2, h0, decide_false, Bool.and_false, Bool.false_and]
        rw [hP2_false]
        by_cases h0 : 0 ≤ ((i * k + s : Nat) : Int) - d
        · have h2 : ¬ (((i * k + s : Nat) : Int) - d < (30 * k : Int)) := fun hx => hnot ⟨h0, hx⟩
          simp only [h0, h2, decide_true, decide_false, Bool.and_false, Bool.false_and]
        · simp only [h0, decide_false, Bool.and_false, Bool.false_and]
  rw [hcongr]
  have hle_sum := filter_length_le_add (pairList 30 k) P1 P2
  have hP1_len : ((pairList 30 k).filter P1).length = overlapBase q * (k - r) := by
    dsimp only [P1]
    rw [filter_pairList_length 30 k (fun i => baseA i && decide (0 ≤ (i : Int) - q) && decide ((i : Int) - q < 30) && baseB ((i : Int) - q).toNat) (fun s => decide (r ≤ s))]
    congr 1
    have hrc : ((List.range k).filter (fun s => decide (r ≤ s))).length = k - r := by
      have hcomp : ((List.range k).filter (fun s => decide (r ≤ s))).length +
                   ((List.range k).filter (fun s => !decide (r ≤ s))).length = (List.range k).length := by
        clear hcongr hle_sum
        induction (List.range k) with
        | nil => simp
        | cons x xs ih => simp only [List.filter_cons]; cases decide (r ≤ x) <;> simp <;> omega
      have hlt_len : ((List.range k).filter (fun s => !decide (r ≤ s))).length = r := by
        have heq : (List.range k).filter (fun s => !decide (r ≤ s)) = List.range r := by
          have hr_le : r ≤ k := Nat.le_of_lt hr_lt
          have hsplit : List.range k = List.range r ++ (List.range (k - r)).map (fun t => r + t) := by
            have h := @List.range_add r (k - r); rwa [show r + (k - r) = k by omega] at h
          rw [hsplit, List.filter_append]
          have hf1 : (List.range r).filter (fun s => !decide (r ≤ s)) = List.range r := by
            apply List.filter_eq_self.mpr
            intro x hx; simp [List.mem_range.mp hx]
          have hf2 : ((List.range (k - r)).map (fun t => r + t)).filter (fun s => !decide (r ≤ s)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro x hx; simp only [List.mem_map, List.mem_range] at hx; rcases hx with ⟨t, _, rfl⟩; simp
          rw [hf1, hf2, List.append_nil]
        rw [heq, List.length_range]
      rw [List.length_range, hlt_len] at hcomp
      omega
    exact hrc
  have hP2_len : ((pairList 30 k).filter P2).length = overlapBase (q + 1) * r := by
    dsimp only [P2]
    rw [filter_pairList_length 30 k (fun i => baseA i && decide (0 ≤ (i : Int) - (q + 1)) && decide ((i : Int) - (q + 1) < 30) && baseB ((i : Int) - (q + 1)).toNat) (fun s => decide (s < r))]
    congr 1
    have heq : (List.range k).filter (fun s => decide (s < r)) = List.range r := by
      have hr_le : r ≤ k := Nat.le_of_lt hr_lt
      have hsplit : List.range k = List.range r ++ (List.range (k - r)).map (fun t => r + t) := by
        have h := @List.range_add r (k - r); rwa [show r + (k - r) = k by omega] at h
      rw [hsplit, List.filter_append]
      have hf1 : (List.range r).filter (fun s => decide (s < r)) = List.range r := by
        apply List.filter_eq_self.mpr
        intro x hx; simp [List.mem_range.mp hx]
      have hf2 : ((List.range (k - r)).map (fun t => r + t)).filter (fun s => decide (s < r)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx; simp only [List.mem_map, List.mem_range] at hx; rcases hx with ⟨t, _, rfl⟩; simp
      rw [hf1, hf2, List.append_nil]
    rw [heq, List.length_range]
  rw [hP1_len, hP2_len] at hle_sum
  have hb1 := overlapBase_le_six q
  have hb2 := overlapBase_le_six (q + 1)
  have hm1 : overlapBase q * (k - r) ≤ 6 * (k - r) := Nat.mul_le_mul_right _ hb1
  have hm2 : overlapBase (q + 1) * r ≤ 6 * r := Nat.mul_le_mul_right _ hb2
  have hsum : 6 * (k - r) + 6 * r = 6 * k := by omega
  omega

end Blowup

section GeneralN

def partA_nat (N x : Nat) : Bool :=
  let q := N / 15
  let m := N % 15
  if x < 30 * q then blowA q x
  else 30 * q ≤ x && x < 30 * q + m

def partB_nat (N x : Nat) : Bool :=
  x < 2 * N && !partA_nat N x

theorem filter_range_lt_le (n len : Nat) :
    ((List.range n).filter (fun t => decide (t < len))).length ≤ len := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : n < len
    · have hsub : ((List.range n).filter (fun t => decide (t < len))).length ≤ n := by
        calc _ ≤ (List.range n).length := List.length_filter_le _ _
          _ = n := List.length_range
      simp [h]; omega
    · simp [h]; exact ih

theorem filter_range_interval_le (n a len : Nat) :
    ((List.range n).filter (fun x => decide (a ≤ x) && decide (x < a + len))).length ≤ len := by
  by_cases hna : n ≤ a
  · have hnil : (List.range n).filter (fun x => decide (a ≤ x) && decide (x < a + len)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp only [List.mem_range] at hx
      simp [show ¬ (a ≤ x) by omega]
    rw [hnil]; simp
  · have hsplit : List.range n = List.range a ++ (List.range (n - a)).map (fun t => a + t) := by
      have h := @List.range_add a (n - a)
      rwa [show a + (n - a) = n by omega] at h
    rw [hsplit, List.filter_append, List.length_append]
    have h1 : (List.range a).filter (fun x => decide (a ≤ x) && decide (x < a + len)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp only [List.mem_range] at hx
      simp [show ¬ (a ≤ x) by omega]
    rw [h1, List.length_nil, Nat.zero_add, filter_map_length]
    have hcongr : (List.range (n - a)).filter (fun t => decide (a ≤ a + t) && decide (a + t < a + len)) =
        (List.range (n - a)).filter (fun t => decide (t < len)) := by
      apply filter_congr_mem
      intro t _
      by_cases ht : t < len
      · simp [ht]
      · simp [ht]
    rw [hcongr]
    exact filter_range_lt_le (n - a) len

theorem partA_count (N : Nat) : ((List.range (2 * N)).filter (partA_nat N)).length = N := by
  let q := N / 15
  let m := N % 15
  have hN : 2 * N = 30 * q + 2 * m := by dsimp only [q, m]; omega
  rw [hN, List.range_add, List.filter_append, List.length_append]
  have h1 : ((List.range (30 * q)).filter (partA_nat N)).length = 15 * q := by
    have hcongr : (List.range (30 * q)).filter (partA_nat N) = (List.range (30 * q)).filter (blowA q) := by
      apply filter_congr_mem
      intro x hx
      simp only [List.mem_range] at hx
      simp [partA_nat, q, hx]
    rw [hcongr]
    by_cases hq : q = 0
    · rw [hq]; simp
    · exact blowA_count q (by omega)
  have h2 : (((List.range (2 * m)).map (fun t => 30 * q + t)).filter (partA_nat N)).length = m := by
    rw [filter_map_length]
    have hsplit : List.range (2 * m) = List.range m ++ (List.range m).map (fun t => m + t) := by
      rw [show 2 * m = m + m by omega, List.range_add]
    rw [hsplit, List.filter_append, List.length_append]
    have hf1 : (List.range m).filter (fun t => partA_nat N (30 * q + t)) = List.range m := by
      apply List.filter_eq_self.mpr
      intro t ht
      simp only [List.mem_range] at ht
      simp [partA_nat, q, m, ht]
    have hf2 : ((List.range m).map (fun t => m + t)).filter (fun t => partA_nat N (30 * q + t)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro t ht
      simp only [List.mem_map, List.mem_range] at ht
      rcases ht with ⟨u, _, rfl⟩
      simp [partA_nat, q, m, show ¬ (30 * q + (m + u) < 30 * q) by omega,
            show ¬ (30 * q + (m + u) < 30 * q + m) by omega]
    rw [hf1, hf2, List.length_range, List.length_nil, Nat.add_zero]
  rw [h1, h2]
  omega

theorem partB_count (N : Nat) : ((List.range (2 * N)).filter (partB_nat N)).length = N := by
  have hcomp : ((List.range (2 * N)).filter (partA_nat N)).length +
               ((List.range (2 * N)).filter (fun x => !partA_nat N x)).length = (List.range (2 * N)).length := by
    induction (List.range (2 * N)) with
    | nil => simp
    | cons x xs ih => cases hpa : partA_nat N x <;> simp [hpa] <;> omega
  have hcongr : (List.range (2 * N)).filter (partB_nat N) =
      (List.range (2 * N)).filter (fun x => !partA_nat N x) := by
    apply filter_congr_mem
    intro x hx
    simp only [List.mem_range] at hx
    simp [partB_nat, hx]
  rw [hcongr]
  have ha := partA_count N
  rw [List.length_range] at hcomp
  omega

def overlapGeneral (N : Nat) (d : Int) : Nat :=
  ((List.range (2 * N)).filter (fun x =>
    partA_nat N x &&
    let y : Int := (x : Int) - d
    0 ≤ y && y < (2 * N : Int) && partB_nat N y.toNat)).length

theorem erdos_36_mrs_1956_universal (N : Nat) (d : Int) :
    5 * overlapGeneral N d ≤ 2 * N + 150 := by
  let q := N / 15
  let m := N % 15
  have hN : 2 * N = 30 * q + 2 * m := by dsimp only [q, m]; omega
  have hm_lt : m < 15 := Nat.mod_lt N (by decide)
  have hlen_sub : ∀ (l : List Nat) (F G : Nat → Bool),
      (∀ x ∈ l, F x = true → G x = true) → (l.filter F).length ≤ (l.filter G).length := by
    intro l F G himp
    induction l with
    | nil => simp
    | cons a as ih =>
      have ih' := ih (fun x hx => himp x (by simp [hx]))
      cases hfa : F a
      · cases hga : G a <;> simp [hfa, hga] <;> omega
      · have hga := himp a (by simp) hfa
        simp [hfa, hga]; omega
  unfold overlapGeneral
  dsimp only
  have hrange : List.range (2 * N) = List.range (30 * q) ++ (List.range (2 * m)).map (fun t => 30 * q + t) := by
    rw [hN, List.range_add]
  rw [hrange, List.filter_append, List.length_append]
  have htail_le : (((List.range (2 * m)).map (fun t => 30 * q + t)).filter (fun (x : Nat) =>
      partA_nat N x &&
      (decide (0 ≤ (x : Int) - d) && decide ((x : Int) - d < (2 * N : Int)) &&
       partB_nat N ((x : Int) - d).toNat))).length ≤ m := by
    rw [filter_map_length]
    have hsub : ((List.range (2 * m)).filter (fun t =>
        partA_nat N (30 * q + t) &&
        (decide (0 ≤ ((30 * q + t : Nat) : Int) - d) && decide (((30 * q + t : Nat) : Int) - d < (2 * N : Int)) &&
         partB_nat N (((30 * q + t : Nat) : Int) - d).toNat))).length ≤
        ((List.range (2 * m)).filter (fun t => decide (t < m))).length := by
      apply hlen_sub
      intro t _ ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      have hpa := ht.1
      simp only [partA_nat, q, show ¬ (30 * (N / 15) + t < 30 * (N / 15)) by omega, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq] at hpa
      simp only [decide_eq_true_eq]
      omega
    exact Nat.le_trans hsub (filter_range_lt_le (2 * m) m)
  have hhead_le : ((List.range (30 * q)).filter (fun (x : Nat) =>
      partA_nat N x &&
      (decide (0 ≤ (x : Int) - d) && decide ((x : Int) - d < (2 * N : Int)) &&
       partB_nat N ((x : Int) - d).toNat))).length ≤ 6 * q + m := by
    have hsplit : ((List.range (30 * q)).filter (fun (x : Nat) =>
        partA_nat N x &&
        (decide (0 ≤ (x : Int) - d) && decide ((x : Int) - d < (2 * N : Int)) &&
         partB_nat N ((x : Int) - d).toNat))).length ≤
        ((List.range (30 * q)).filter (fun (x : Nat) =>
          (blowA q x && decide (0 ≤ (x : Int) - d) && decide ((x : Int) - d < (30 * q : Int)) &&
           blowB q ((x : Int) - d).toNat) ||
          (decide (30 * q + m ≤ ((x : Int) - d).toNat) && decide (((x : Int) - d).toNat < 30 * q + 2 * m) &&
           decide (0 ≤ (x : Int) - d)))).length := by
      apply hlen_sub
      intro x hx hfx
      simp only [List.mem_range] at hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfx
      rcases hfx with ⟨hpa, ⟨⟨hy0, hy_lt⟩, hpb⟩⟩
      have hpa' : blowA q x = true := by simpa [partA_nat, q, hx] using hpa
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hy30 : (x : Int) - d < (30 * q : Int)
      · left
        have hy_nat : ((x : Int) - d).toNat < 30 * q := by omega
        have hpb' : blowB q ((x : Int) - d).toNat = true := by
          simp only [partB_nat, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hpb
          have hpa_false : partA_nat N ((x : Int) - d).toNat = false := hpb.2
          have hba_false : blowA q ((x : Int) - d).toNat = false := by
            simpa [partA_nat, q, hy_nat] using hpa_false
          unfold blowA at hba_false
          simp only [hy_nat, decide_true, Bool.true_and] at hba_false
          unfold blowB
          simp only [hy_nat, decide_true, Bool.true_and]
          have hdiv : ((x : Int) - d).toNat / q < 30 := by
            have hq0 : q > 0 := by
              by_cases hz : q = 0
              · rw [hz] at hy_nat; omega
              · omega
            exact Nat.div_lt_of_lt_mul (by omega)
          unfold baseA at hba_false
          simp only [hdiv, decide_true, Bool.true_and] at hba_false
          unfold baseB
          simp only [hdiv, decide_true, Bool.true_and, hba_false, Bool.not_false]
        exact ⟨⟨⟨hpa', hy0⟩, hy30⟩, hpb'⟩
      · right
        have hy_ge30 : 30 * q ≤ ((x : Int) - d).toNat := by omega
        have hy_lt2 : ((x : Int) - d).toNat < 30 * q + 2 * m := by omega
        simp only [partB_nat, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hpb
        have hpa_false : partA_nat N ((x : Int) - d).toNat = false := hpb.2
        have hy_gem : 30 * q + m ≤ ((x : Int) - d).toNat := by
          by_cases hltm : ((x : Int) - d).toNat < 30 * q + m
          · exfalso
            have htrue : partA_nat N ((x : Int) - d).toNat = true := by
              simp [partA_nat, q, m, show ¬ (((x : Int) - d).toNat < 30 * q) by omega, hy_ge30, hltm]
            rw [htrue] at hpa_false
            contradiction
          · omega
        exact ⟨⟨hy_gem, hy_lt2⟩, hy0⟩
    have hadd := filter_length_le_add (List.range (30 * q))
      (fun (x : Nat) => blowA q x && decide (0 ≤ (x : Int) - d) && decide ((x : Int) - d < (30 * q : Int)) &&
                 blowB q ((x : Int) - d).toNat)
      (fun (x : Nat) => decide (30 * q + m ≤ ((x : Int) - d).toNat) && decide (((x : Int) - d).toNat < 30 * q + 2 * m) &&
                 decide (0 ≤ (x : Int) - d))
    have hblow_le : ((List.range (30 * q)).filter (fun (x : Nat) =>
        blowA q x && decide (0 ≤ (x : Int) - d) && decide ((x : Int) - d < (30 * q : Int)) &&
        blowB q ((x : Int) - d).toNat)).length ≤ 6 * q := by
      by_cases hq : q = 0
      · rw [hq]; simp
      · have hq1 : q ≥ 1 := by omega
        have hb := overlapBlow_le q hq1 d
        unfold overlapBlow at hb
        have heq : (List.range (30 * q)).filter (fun (x : Nat) =>
            blowA q x && decide (0 ≤ (x : Int) - d) && decide ((x : Int) - d < (30 * q : Int)) &&
            blowB q ((x : Int) - d).toNat) =
            (List.range (30 * q)).filter (fun (x : Nat) =>
            blowA q x &&
            let y : Int := (x : Int) - d
            decide (0 ≤ y) && decide (y < (30 * q : Int)) && blowB q y.toNat) := by
          apply filter_congr_mem
          intro x _
          dsimp only
          simp only [Bool.and_assoc]
        rw [heq]
        exact hb
    have hwin_le : ((List.range (30 * q)).filter (fun (x : Nat) =>
        decide (30 * q + m ≤ ((x : Int) - d).toNat) && decide (((x : Int) - d).toNat < 30 * q + 2 * m) &&
        decide (0 ≤ (x : Int) - d))).length ≤ m := by
      by_cases hd_nonneg : 0 ≤ d
      · have hsub : ((List.range (30 * q)).filter (fun (x : Nat) =>
            decide (30 * q + m ≤ ((x : Int) - d).toNat) && decide (((x : Int) - d).toNat < 30 * q + 2 * m) &&
            decide (0 ≤ (x : Int) - d))).length ≤
            ((List.range (30 * q)).filter (fun (x : Nat) =>
              decide (30 * q + m + d.toNat ≤ x) && decide (x < (30 * q + m + d.toNat) + m))).length := by
          apply hlen_sub
          intro x _ hx
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
          omega
        exact Nat.le_trans hsub (filter_range_interval_le (30 * q) (30 * q + m + d.toNat) m)
      · have hneg : d < 0 := by omega
        let k := (-d).toNat
        have hsub : ((List.range (30 * q)).filter (fun (x : Nat) =>
            decide (30 * q + m ≤ ((x : Int) - d).toNat) && decide (((x : Int) - d).toNat < 30 * q + 2 * m) &&
            decide (0 ≤ (x : Int) - d))).length ≤
            ((List.range (30 * q)).filter (fun (x : Nat) =>
              decide (30 * q + m - k ≤ x) && decide (x < (30 * q + m - k) + m))).length := by
          apply hlen_sub
          intro x _ hx
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
          dsimp only [k]
          omega
        exact Nat.le_trans hsub (filter_range_interval_le (30 * q) (30 * q + m - k) m)
    omega
  omega

end GeneralN

end Erdos36MRS1956

#print axioms Erdos36MRS1956.erdos_36_mrs_1956_universal
