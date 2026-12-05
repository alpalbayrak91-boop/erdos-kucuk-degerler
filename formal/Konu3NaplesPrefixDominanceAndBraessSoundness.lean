/-
  Konu3NaplesPrefixDominanceAndBraessSoundness.lean

  WHAT THIS FILE PROVES (100% Universal Pure-Init Lean 4, zero sorry, zero decide):
  1. Exact L1 Anti-Braess Penalty Law (`naples_l1_exact_penalty_law`,
     `naples_l1_never_improves`, `naples_l1_eq_iff_zero_backward`,
     `naples_l1_strict_braess_iff_pos_backward`):
     For any preference vector `as : List Int`, any forward-only schedule `p0`
     (`ForwardSchedule as p0`), and any backward-capable schedule `pk` of equal
     length occupying a permutation of the same street spots (`sumInt pk = sumInt p0`),
       totalAbsDisp as pk = totalAbsDisp as p0 + 2 * totalBackward as pk.
     Hence backward movement never reduces total L1 displacement, preserves L1
     displacement iff zero backward steps occur (`E(n)`), and strictly increases
     L1 displacement (Braess penalty `B(n)`) iff at least one backward step occurs.
  2. Universal Heterogeneous rho-Naples Prefix-Dominance & No-Overflow Soundness
     (`occupied_interval_strict_gap`, `no_overflow_under_prefix_dominance`,
     `rho_naples_prefix_dominance_step`):
     For two street occupancy bitvectors `occLow` and `occHigh` satisfying
     `PrefixDominates occLow occHigh`, if a car parks at vacant spot `sLow` in
     `occLow`, then `[sLow, n - 1]` cannot be completely full in `occHigh` (so
     increasing backward radii strictly preserves parkability), and parking at
     any vacant spot `sHigh` in `occHigh` without skipping vacant spots in
     `[sLow, sHigh)` preserves `PrefixDominates`.

  WHAT THIS FILE DOES NOT PROVE:
  - It does NOT prove the open L_infinity max-displacement non-improvement
    conjecture (`max_i |pk(i) - a_i| >= max_i |p0(i) - a_i|`), which is checked
    computationally up to n = 6 exhaustively and n <= 17 via adversarial search.
  - It does NOT prove closed-form asymptotic formulas for E(n) or B(n).
-/

set_option warningAsError true

namespace AlpLab.Konu3.NaplesSoundness

/-! ## Part 1: Universal L1 Anti-Braess Exact Penalty Law -/

def backwardStep (a p : Int) : Int :=
  if p < a then a - p else 0

def absDisp (a p : Int) : Int :=
  if p < a then a - p else p - a

theorem backwardStep_nonneg (a p : Int) : 0 ≤ backwardStep a p := by
  unfold backwardStep
  split <;> omega

theorem absDisp_eq_signed_add_two_backward (a p : Int) :
    absDisp a p = (p - a) + 2 * backwardStep a p := by
  unfold absDisp backwardStep
  split <;> omega

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def totalAbsDisp : List Int → List Int → Int
  | a :: as, p :: ps => absDisp a p + totalAbsDisp as ps
  | _, _ => 0

def totalSignedDisp : List Int → List Int → Int
  | a :: as, p :: ps => (p - a) + totalSignedDisp as ps
  | _, _ => 0

def totalBackward : List Int → List Int → Int
  | a :: as, p :: ps => backwardStep a p + totalBackward as ps
  | _, _ => 0

theorem totalBackward_nonneg : ∀ (as ps : List Int), 0 ≤ totalBackward as ps := by
  intro as
  induction as with
  | nil =>
    intro ps
    simp [totalBackward]
  | cons a as ih =>
    intro ps
    cases ps with
    | nil => simp [totalBackward]
    | cons p ps =>
      simp only [totalBackward]
      have h1 := backwardStep_nonneg a p
      have h2 := ih ps
      omega

theorem totalSignedDisp_eq_sub_sum :
    ∀ (as ps : List Int),
      as.length = ps.length →
      totalSignedDisp as ps = sumInt ps - sumInt as := by
  intro as
  induction as with
  | nil =>
    intro ps hlen
    cases ps with
    | nil => simp [totalSignedDisp, sumInt]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro ps hlen
    cases ps with
    | nil => simp at hlen
    | cons p ps =>
      simp only [List.length_cons] at hlen
      have hsub : as.length = ps.length := by omega
      have hrec := ih ps hsub
      simp only [totalSignedDisp, sumInt]
      omega

theorem totalAbsDisp_eq_signed_add_two_backward :
    ∀ (as ps : List Int),
      totalAbsDisp as ps = totalSignedDisp as ps + 2 * totalBackward as ps := by
  intro as
  induction as with
  | nil =>
    intro ps
    simp [totalAbsDisp, totalSignedDisp, totalBackward]
  | cons a as ih =>
    intro ps
    cases ps with
    | nil => simp [totalAbsDisp, totalSignedDisp, totalBackward]
    | cons p ps =>
      simp only [totalAbsDisp, totalSignedDisp, totalBackward]
      have h1 := absDisp_eq_signed_add_two_backward a p
      have h2 := ih ps
      omega

inductive ForwardSchedule : List Int → List Int → Prop where
  | nil : ForwardSchedule [] []
  | cons {a p : Int} {as ps : List Int} :
      a ≤ p → ForwardSchedule as ps → ForwardSchedule (a :: as) (p :: ps)

theorem forwardSchedule_length {as ps : List Int} (h : ForwardSchedule as ps) :
    as.length = ps.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem forwardSchedule_zero_backward {as ps : List Int} (h : ForwardSchedule as ps) :
    totalBackward as ps = 0 := by
  induction h with
  | nil => rfl
  | @cons a p _ _ hap _ ih =>
    simp only [totalBackward, backwardStep]
    split <;> omega

theorem naples_l1_exact_penalty_law
    (as p0 pk : List Int)
    (hf : ForwardSchedule as p0)
    (hlen : as.length = pk.length)
    (hperm : sumInt pk = sumInt p0) :
    totalAbsDisp as pk = totalAbsDisp as p0 + 2 * totalBackward as pk := by
  have hlen0 := forwardSchedule_length hf
  have hzero := forwardSchedule_zero_backward hf
  have hs0 := totalSignedDisp_eq_sub_sum as p0 hlen0
  have hsk := totalSignedDisp_eq_sub_sum as pk hlen
  have ha0 := totalAbsDisp_eq_signed_add_two_backward as p0
  have hak := totalAbsDisp_eq_signed_add_two_backward as pk
  omega

theorem naples_l1_never_improves
    (as p0 pk : List Int)
    (hf : ForwardSchedule as p0)
    (hlen : as.length = pk.length)
    (hperm : sumInt pk = sumInt p0) :
    totalAbsDisp as p0 ≤ totalAbsDisp as pk := by
  have hlaw := naples_l1_exact_penalty_law as p0 pk hf hlen hperm
  have hnn := totalBackward_nonneg as pk
  omega

theorem naples_l1_eq_iff_zero_backward
    (as p0 pk : List Int)
    (hf : ForwardSchedule as p0)
    (hlen : as.length = pk.length)
    (hperm : sumInt pk = sumInt p0) :
    totalAbsDisp as pk = totalAbsDisp as p0 ↔ totalBackward as pk = 0 := by
  have hlaw := naples_l1_exact_penalty_law as p0 pk hf hlen hperm
  omega

theorem naples_l1_strict_braess_iff_pos_backward
    (as p0 pk : List Int)
    (hf : ForwardSchedule as p0)
    (hlen : as.length = pk.length)
    (hperm : sumInt pk = sumInt p0) :
    totalAbsDisp as p0 < totalAbsDisp as pk ↔ 0 < totalBackward as pk := by
  have hlaw := naples_l1_exact_penalty_law as p0 pk hf hlen hperm
  have hnn := totalBackward_nonneg as pk
  omega

/-! ## Part 2: Universal Heterogeneous rho-Naples Prefix Dominance -/

def b2n (b : Bool) : Nat :=
  if b then 1 else 0

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by
  cases b <;> simp [b2n]

def prefixOcc : Nat → List Bool → Nat
  | 0, _ => 0
  | _, [] => 0
  | m + 1, b :: bs => b2n b + prefixOcc m bs

def setSpot : Nat → List Bool → List Bool
  | _, [] => []
  | 0, _ :: bs => true :: bs
  | s + 1, b :: bs => b :: setSpot s bs

def isVacant : Nat → List Bool → Prop
  | _, [] => False
  | 0, b :: _ => b = false
  | s + 1, _ :: bs => isVacant s bs

def isOccupied : Nat → List Bool → Prop
  | _, [] => False
  | 0, b :: _ => b = true
  | s + 1, _ :: bs => isOccupied s bs

theorem setSpot_length : ∀ (s : Nat) (occ : List Bool), (setSpot s occ).length = occ.length := by
  intro s
  induction s with
  | zero =>
    intro occ
    cases occ <;> simp [setSpot]
  | succ s ih =>
    intro occ
    cases occ with
    | nil => simp [setSpot]
    | cons b bs => simp [setSpot, ih bs]

theorem isVacant_lt_length : ∀ (s : Nat) (occ : List Bool), isVacant s occ → s < occ.length := by
  intro s
  induction s with
  | zero =>
    intro occ h
    cases occ with
    | nil => exact False.elim h
    | cons _ bs => simp
  | succ s ih =>
    intro occ h
    cases occ with
    | nil => exact False.elim h
    | cons _ bs =>
      have hsub := ih bs h
      simp
      omega

theorem prefixOcc_succ_le :
    ∀ (m : Nat) (occ : List Bool), prefixOcc (m + 1) occ ≤ prefixOcc m occ + 1 := by
  intro m
  induction m with
  | zero =>
    intro occ
    cases occ with
    | nil => simp [prefixOcc]
    | cons b bs =>
      simp only [prefixOcc]
      have hb := b2n_le_one b
      omega
  | succ m ih =>
    intro occ
    cases occ with
    | nil => simp [prefixOcc]
    | cons b bs =>
      simp only [prefixOcc]
      have hm := ih bs
      omega

theorem prefixOcc_succ_vacant :
    ∀ (s : Nat) (occ : List Bool), isVacant s occ → prefixOcc (s + 1) occ = prefixOcc s occ := by
  intro s
  induction s with
  | zero =>
    intro occ h
    cases occ with
    | nil => exact False.elim h
    | cons b bs =>
      simp only [isVacant] at h
      subst h
      simp [prefixOcc, b2n]
  | succ s ih =>
    intro occ h
    cases occ with
    | nil => exact False.elim h
    | cons b bs =>
      simp only [isVacant] at h
      have hrec := ih bs h
      simp only [prefixOcc]
      omega

theorem prefixOcc_succ_occupied :
    ∀ (s : Nat) (occ : List Bool),
      isOccupied s occ → prefixOcc (s + 1) occ = prefixOcc s occ + 1 := by
  intro s
  induction s with
  | zero =>
    intro occ h
    cases occ with
    | nil => exact False.elim h
    | cons b bs =>
      simp only [isOccupied] at h
      subst h
      simp [prefixOcc, b2n]
  | succ s ih =>
    intro occ h
    cases occ with
    | nil => exact False.elim h
    | cons b bs =>
      simp only [isOccupied] at h
      have hrec := ih bs h
      simp only [prefixOcc]
      omega

theorem prefixOcc_setSpot_vacant :
    ∀ (m s : Nat) (occ : List Bool),
      isVacant s occ →
      prefixOcc m (setSpot s occ) = prefixOcc m occ + (if s < m then 1 else 0) := by
  intro m
  induction m with
  | zero =>
    intro s occ _
    simp [prefixOcc]
  | succ m ih =>
    intro s occ hvac
    cases occ with
    | nil =>
      cases s <;> simp [isVacant] at hvac
    | cons b bs =>
      cases s with
      | zero =>
        simp only [isVacant] at hvac
        subst hvac
        simp [setSpot, prefixOcc, b2n]
        omega
      | succ s =>
        simp only [isVacant] at hvac
        have hrec := ih s bs hvac
        simp only [setSpot, prefixOcc]
        rw [hrec]
        split <;> split <;> omega

def PrefixDominates (occLow occHigh : List Bool) : Prop :=
  occLow.length = occHigh.length ∧
  prefixOcc occLow.length occLow = prefixOcc occHigh.length occHigh ∧
  ∀ m : Nat, prefixOcc m occLow ≤ prefixOcc m occHigh

theorem occupied_interval_strict_gap
    (occLow occHigh : List Bool)
    (sLow : Nat)
    (hvac : isVacant sLow occLow)
    (hbase : prefixOcc sLow occLow ≤ prefixOcc sLow occHigh) :
    ∀ (k : Nat),
      (∀ j : Nat, sLow ≤ j → j ≤ sLow + k → isOccupied j occHigh) →
      prefixOcc (sLow + 1 + k) occLow + 1 ≤ prefixOcc (sLow + 1 + k) occHigh := by
  intro k
  induction k with
  | zero =>
    intro hocc
    have hv := prefixOcc_succ_vacant sLow occLow hvac
    have ho := prefixOcc_succ_occupied sLow occHigh (hocc sLow (by omega) (by omega))
    have heq : sLow + 1 + 0 = sLow + 1 := by omega
    rw [heq]
    omega
  | succ k ih =>
    intro hocc
    have prev := ih (fun j hj1 hj2 => hocc j hj1 (by omega))
    have hstepLow := prefixOcc_succ_le (sLow + 1 + k) occLow
    have hoccNext := hocc (sLow + 1 + k) (by omega) (by omega)
    have hstepHigh := prefixOcc_succ_occupied (sLow + 1 + k) occHigh hoccNext
    have heq : sLow + 1 + (k + 1) = (sLow + 1 + k) + 1 := by omega
    rw [heq]
    omega

theorem no_overflow_under_prefix_dominance
    (occLow occHigh : List Bool)
    (sLow : Nat)
    (hdom : PrefixDominates occLow occHigh)
    (hvac : isVacant sLow occLow)
    (hall : ∀ j : Nat, sLow ≤ j → j < occHigh.length → isOccupied j occHigh) :
    False := by
  have hslt0 := isVacant_lt_length sLow occLow hvac
  have hslt : sLow < occHigh.length := by
    rw [← hdom.1]
    exact hslt0
  let k := occHigh.length - sLow - 1
  have hgap := occupied_interval_strict_gap occLow occHigh sLow hvac (hdom.2.2 sLow) k
    (fun j hj1 hj2 => hall j hj1 (by omega))
  have hk_eq : sLow + 1 + k = occHigh.length := by omega
  rw [hk_eq, ← hdom.1] at hgap
  have htot := hdom.2.1
  rw [← hdom.1] at htot
  omega

theorem rho_naples_prefix_dominance_step
    (occLow occHigh : List Bool)
    (sLow sHigh : Nat)
    (hdom : PrefixDominates occLow occHigh)
    (hvacLow : isVacant sLow occLow)
    (hvacHigh : isVacant sHigh occHigh)
    (hnoSkip : ∀ j : Nat, sLow ≤ j → j < sHigh → isOccupied j occHigh) :
    PrefixDominates (setSpot sLow occLow) (setSpot sHigh occHigh) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [setSpot_length, setSpot_length, hdom.1]
  · rw [setSpot_length, setSpot_length]
    have hsltLow := isVacant_lt_length sLow occLow hvacLow
    have hsltHigh := isVacant_lt_length sHigh occHigh hvacHigh
    have hwLow := prefixOcc_setSpot_vacant occLow.length sLow occLow hvacLow
    have hwHigh := prefixOcc_setSpot_vacant occHigh.length sHigh occHigh hvacHigh
    rw [hwLow, hwHigh]
    have htot := hdom.2.1
    simp [hsltLow, hsltHigh] at *
    omega
  · intro m
    have hwLow := prefixOcc_setSpot_vacant m sLow occLow hvacLow
    have hwHigh := prefixOcc_setSpot_vacant m sHigh occHigh hvacHigh
    rw [hwLow, hwHigh]
    have hm := hdom.2.2 m
    by_cases hLm : sLow < m
    · by_cases hHm : sHigh < m
      · simp [hLm, hHm]
        omega
      · simp [hLm, hHm]
        let k := m - sLow - 1
        have hgap := occupied_interval_strict_gap occLow occHigh sLow hvacLow (hdom.2.2 sLow) k
          (fun j hj1 hj2 => hnoSkip j hj1 (by omega))
        have hk_eq : sLow + 1 + k = m := by omega
        rw [hk_eq] at hgap
        exact hgap
    · simp [hLm]
      split <;> omega

#print axioms naples_l1_exact_penalty_law
#print axioms naples_l1_never_improves
#print axioms naples_l1_eq_iff_zero_backward
#print axioms naples_l1_strict_braess_iff_pos_backward
#print axioms no_overflow_under_prefix_dominance
#print axioms rho_naples_prefix_dominance_step

end AlpLab.Konu3.NaplesSoundness
