/-!
# Universal 2-Bootstrap Perimeter Lower Bound & Verified Grid 2-Burning Witnesses

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
Date: 2026-12-07

Scope & Honesty Declaration:
- Part 1 (Theorems `perim_empty`, `perim_full`, `perim_add_cell_exact`,
  `perim_add_seed_le`, `perim_auto_spread_le`, `perim_run2Burning_le`,
  `two_burning_perimeter_lower_bound`) is 100% UNIVERSAL over all `m >= 1, n >= 1`
  and all seed sequences, proved purely by structural induction and `omega` in
  Pure-Init Lean 4 (zero `decide`, zero `sorry`, zero Mathlib imports).
- Part 2 (`witness_*` theorems) certifies finite explicit upper-bound witnesses
  on the new column `P_m x P_8` (`m = 1..7`) and square grids via kernel
  evaluation (`rfl`) of `sim2Burning`, matching Jacobs-Messinger-Trenk
  (arXiv:2411.02050v2).
-/

namespace Grid2Burning

/-! ## Part 0: Finite range sums -/

def sumRange : Nat -> (Nat -> Nat) -> Nat
  | 0, _ => 0
  | k + 1, f => sumRange k f + f k

theorem sumRange_congr {k : Nat} {f g : Nat -> Nat}
    (h : forall i, i < k -> f i = g i) : sumRange k f = sumRange k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_zero (k : Nat) : sumRange k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]

theorem sumRange_const (k c : Nat) : sumRange k (fun _ => c) = k * c := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    rw [Nat.succ_mul]

theorem sumRange_point_update {k idx : Nat} {f g : Nat -> Nat}
    (hidx : idx < k)
    (hother : forall i, i < k -> i != idx -> f i = g i) :
    sumRange k f + g idx = sumRange k g + f idx := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [sumRange]
    by_cases hk : k = idx
    · subst hk
      have hpre : sumRange k f = sumRange k g :=
        sumRange_congr (fun i hi => hother i (Nat.lt_succ_of_lt hi) (by simp; omega))
      omega
    · have hidx' : idx < k := by omega
      have hrec := ih hidx' (fun i hi hne => hother i (Nat.lt_succ_of_lt hi) hne)
      have hlast : f k = g k := hother k (Nat.lt_succ_self k) (by simp [hk])
      omega

theorem sumRange_two_point_update {k i1 i2 : Nat} {f g : Nat -> Nat}
    (h1 : i1 < k) (h2 : i2 < k) (hne : i1 != i2)
    (hother : forall i, i < k -> i != i1 -> i != i2 -> f i = g i) :
    sumRange k f + g i1 + g i2 = sumRange k g + f i1 + f i2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [sumRange]
    by_cases hk1 : k = i1
    · subst hk1
      have h2' : i2 < k := by simp at hne; omega
      have hpu := sumRange_point_update (k := k) (idx := i2) (f := f) (g := g) h2'
        (fun i hi hi2 => hother i (Nat.lt_succ_of_lt hi) (by simp; omega) hi2)
      omega
    · by_cases hk2 : k = i2
      · subst hk2
        have h1' : i1 < k := by omega
        have hpu := sumRange_point_update (k := k) (idx := i1) (f := f) (g := g) h1'
          (fun i hi hi1 => hother i (Nat.lt_succ_of_lt hi) hi1 (by simp; omega))
        omega
      · have h1' : i1 < k := by omega
        have h2' : i2 < k := by omega
        have hrec := ih h1' h2' (fun i hi hi1 hi2 => hother i (Nat.lt_succ_of_lt hi) hi1 hi2)
        have hlast : f k = g k := hother k (Nat.lt_succ_self k) (by simp [hk1]) (by simp [hk2])
        omega

private theorem sumRange_indicator_endpoints (k a : Nat) (hk : 1 <= k) (f : Nat -> Nat)
    (h0 : f 0 = a) (hk1 : f k = a) (hmid : forall i, 0 < i -> i < k -> f i = 0) :
    sumRange (k + 1) f = 2 * a := by
  simp only [sumRange, hk1]
  have hpre : forall j, j < k -> sumRange (j + 1) f = a := by
    intro j hj
    induction j with
    | zero => simp [sumRange, h0]
    | succ j ih =>
      have hstep : f (j + 1) = 0 := hmid (j + 1) (Nat.succ_pos j) hj
      have hprev : sumRange (j + 1) f = a := ih (by omega)
      rw [sumRange, hprev, hstep, Nat.add_zero]
  have hkm : sumRange k f = a := by
    cases k with
    | zero => omega
    | succ k' => exact hpre k' (Nat.lt_succ_self k')
  omega

/-! ## Part 1: Grid state, perimeter, and exact single-cell identity -/

abbrev GridState := Nat -> Nat -> Bool

def cellAt (m n : Nat) (B : GridState) (r c : Nat) : Bool :=
  if r < m ∧ c < n then B r c else false

def b2n (b : Bool) : Nat := if b then 1 else 0

def setCell (B : GridState) (r0 c0 : Nat) : GridState :=
  fun r c => if r = r0 ∧ c = c0 then true else B r c

def hEdge (m n : Nat) (B : GridState) (r c : Nat) : Nat :=
  let left := if c = 0 then false else cellAt m n B r (c - 1)
  let right := cellAt m n B r c
  if left != right then 1 else 0

def vEdge (m n : Nat) (B : GridState) (r c : Nat) : Nat :=
  let up := if r = 0 then false else cellAt m n B (r - 1) c
  let down := cellAt m n B r c
  if up != down then 1 else 0

def perimH (m n : Nat) (B : GridState) : Nat :=
  sumRange m (fun r => sumRange (n + 1) (fun c => hEdge m n B r c))

def perimV (m n : Nat) (B : GridState) : Nat :=
  sumRange (m + 1) (fun r => sumRange n (fun c => vEdge m n B r c))

def perim (m n : Nat) (B : GridState) : Nat :=
  perimH m n B + perimV m n B

def burnedDeg (m n : Nat) (B : GridState) (r c : Nat) : Nat :=
  b2n (if c = 0 then false else cellAt m n B r (c - 1)) +
  b2n (cellAt m n B r (c + 1)) +
  b2n (if r = 0 then false else cellAt m n B (r - 1) c) +
  b2n (cellAt m n B (r + 1) c)

theorem perim_congr {m n : Nat} {B1 B2 : GridState}
    (h : forall r c, r < m -> c < n -> B1 r c = B2 r c) :
    perim m n B1 = perim m n B2 := by
  have hcell : forall r c, cellAt m n B1 r c = cellAt m n B2 r c := by
    intro r c; unfold cellAt
    by_cases hrc : r < m ∧ c < n
    · simp [hrc, h r c hrc.1 hrc.2]
    · simp [hrc]
  unfold perim perimH perimV
  have h1 : sumRange m (fun r => sumRange (n + 1) (fun c => hEdge m n B1 r c)) =
      sumRange m (fun r => sumRange (n + 1) (fun c => hEdge m n B2 r c)) := by
    apply sumRange_congr; intro r _
    apply sumRange_congr; intro c _
    unfold hEdge; simp [hcell]
  have h2 : sumRange (m + 1) (fun r => sumRange n (fun c => vEdge m n B1 r c)) =
      sumRange (m + 1) (fun r => sumRange n (fun c => vEdge m n B2 r c)) := by
    apply sumRange_congr; intro r _
    apply sumRange_congr; intro c _
    unfold vEdge; simp [hcell]
  omega

theorem perim_empty (m n : Nat) : perim m n (fun _ _ => false) = 0 := by
  unfold perim perimH perimV
  have h1 : sumRange m (fun r => sumRange (n + 1) (fun c => hEdge m n (fun _ _ => false) r c)) = 0 := by
    rw [sumRange_congr (g := fun _ => 0)]
    · exact sumRange_zero m
    · intro r _
      rw [sumRange_congr (g := fun _ => 0)]
      · exact sumRange_zero (n + 1)
      · intro c _; simp [hEdge, cellAt]
  have h2 : sumRange (m + 1) (fun r => sumRange n (fun c => vEdge m n (fun _ _ => false) r c)) = 0 := by
    rw [sumRange_congr (g := fun _ => 0)]
    · exact sumRange_zero (m + 1)
    · intro r _
      rw [sumRange_congr (g := fun _ => 0)]
      · exact sumRange_zero n
      · intro c _; simp [vEdge, cellAt]
  omega

theorem perim_full (m n : Nat) (hm : 1 <= m) (hn : 1 <= n) :
    perim m n (fun _ _ => true) = 2 * m + 2 * n := by
  unfold perim perimH perimV
  have hH : sumRange m (fun r => sumRange (n + 1) (fun c => hEdge m n (fun _ _ => true) r c)) = 2 * m := by
    have hrow : forall r, r < m -> sumRange (n + 1) (fun c => hEdge m n (fun _ _ => true) r c) = 2 := by
      intro r hr
      have := sumRange_indicator_endpoints n 1 hn (fun c => hEdge m n (fun _ _ => true) r c)
      apply this
      · simp [hEdge, cellAt, hr]; omega
      · simp [hEdge, cellAt, hr]; omega
      · intro c hc0 hcn
        simp [hEdge, cellAt, hr, hcn, Nat.ne_of_gt hc0]
        omega
    rw [sumRange_congr hrow, sumRange_const]
    omega
  have hV : sumRange (m + 1) (fun r => sumRange n (fun c => vEdge m n (fun _ _ => true) r c)) = 2 * n := by
    apply sumRange_indicator_endpoints m n hm
    · rw [sumRange_congr (g := fun _ => 1)]
      · rw [sumRange_const]; omega
      · intro c hc; simp [vEdge, cellAt, hc]; omega
    · rw [sumRange_congr (g := fun _ => 1)]
      · rw [sumRange_const]; omega
      · intro c hc; simp [vEdge, cellAt, hc]; omega
    · intro r hr0 hrm
      rw [sumRange_congr (g := fun _ => 0)]
      · exact sumRange_zero n
      · intro c hc
        simp [vEdge, cellAt, hrm, hc, Nat.ne_of_gt hr0]
        omega
  omega

private theorem edge_flip_left (b : Bool) :
    (if b != true then 1 else 0) + 2 * b2n b = (if b != false then 1 else 0) + 1 := by
  cases b <;> rfl

private theorem edge_flip_right (b : Bool) :
    (if true != b then 1 else 0) + 2 * b2n b = (if false != b then 1 else 0) + 1 := by
  cases b <;> rfl

theorem perimH_add_cell {m n r0 c0 : Nat} {B : GridState}
    (hr0 : r0 < m) (hc0 : c0 < n) (hfalse : B r0 c0 = false) :
    perimH m n (setCell B r0 c0) +
      2 * (b2n (if c0 = 0 then false else cellAt m n B r0 (c0 - 1)) +
           b2n (cellAt m n B r0 (c0 + 1))) =
    perimH m n B + 2 := by
  unfold perimH
  let B' := setCell B r0 c0
  have hrow_other : forall r, r < m -> r != r0 ->
      sumRange (n + 1) (fun c => hEdge m n B r c) =
      sumRange (n + 1) (fun c => hEdge m n B' r c) := by
    intro r _ hne
    have hrne : r ≠ r0 := by simp at hne; exact hne
    apply sumRange_congr; intro c _
    unfold hEdge cellAt B' setCell
    simp [hrne]
  have houter := sumRange_point_update (k := m) (idx := r0)
    (f := fun r => sumRange (n + 1) (fun c => hEdge m n B r c))
    (g := fun r => sumRange (n + 1) (fun c => hEdge m n B' r c))
    hr0 hrow_other
  have hcol_other : forall c, c < n + 1 -> c != c0 -> c != c0 + 1 ->
      hEdge m n B r0 c = hEdge m n B' r0 c := by
    intro c _ hne1 hne2
    have hc1 : c ≠ c0 := by simp at hne1; exact hne1
    have hc2 : c ≠ c0 + 1 := by simp at hne2; exact hne2
    unfold hEdge cellAt B' setCell
    by_cases hcz : c = 0
    · subst hcz; simp [hc1]
    · have hcm1 : c - 1 ≠ c0 := by omega
      simp [hcz, hc1, hcm1]
  have hinner := sumRange_two_point_update (k := n + 1) (i1 := c0) (i2 := c0 + 1)
    (f := fun c => hEdge m n B r0 c)
    (g := fun c => hEdge m n B' r0 c)
    (by omega) (by omega) (by simp) hcol_other
  have hleft : hEdge m n B' r0 c0 + 2 * b2n (if c0 = 0 then false else cellAt m n B r0 (c0 - 1)) =
      hEdge m n B r0 c0 + 1 := by
    unfold hEdge
    have hcB : cellAt m n B r0 c0 = false := by simp [cellAt, hr0, hc0, hfalse]
    have hcB' : cellAt m n B' r0 c0 = true := by simp [cellAt, hr0, hc0, B', setCell]
    have hnb : (if c0 = 0 then false else cellAt m n B' r0 (c0 - 1)) =
               (if c0 = 0 then false else cellAt m n B r0 (c0 - 1)) := by
      by_cases h0 : c0 = 0
      · simp [h0]
      · have hne : c0 - 1 ≠ c0 := by omega
        simp [h0, cellAt, B', setCell, hne]
    rw [hcB, hcB', hnb]
    exact edge_flip_left _
  have hright : hEdge m n B' r0 (c0 + 1) + 2 * b2n (cellAt m n B r0 (c0 + 1)) =
      hEdge m n B r0 (c0 + 1) + 1 := by
    unfold hEdge
    have hne : c0 + 1 ≠ 0 := by omega
    have hsub : c0 + 1 - 1 = c0 := by omega
    have hcB : cellAt m n B r0 c0 = false := by simp [cellAt, hr0, hc0, hfalse]
    have hcB' : cellAt m n B' r0 c0 = true := by simp [cellAt, hr0, hc0, B', setCell]
    have hnb : cellAt m n B' r0 (c0 + 1) = cellAt m n B r0 (c0 + 1) := by
      simp [cellAt, B', setCell]
    simp only [hne, ite_false, hsub, hcB, hcB', hnb]
    exact edge_flip_right _
  dsimp only [B'] at houter hinner hleft hright
  omega

theorem perimV_add_cell {m n r0 c0 : Nat} {B : GridState}
    (hr0 : r0 < m) (hc0 : c0 < n) (hfalse : B r0 c0 = false) :
    perimV m n (setCell B r0 c0) +
      2 * (b2n (if r0 = 0 then false else cellAt m n B (r0 - 1) c0) +
           b2n (cellAt m n B (r0 + 1) c0)) =
    perimV m n B + 2 := by
  unfold perimV
  let B' := setCell B r0 c0
  have hrow_other : forall r, r < m + 1 -> r != r0 -> r != r0 + 1 ->
      sumRange n (fun c => vEdge m n B r c) =
      sumRange n (fun c => vEdge m n B' r c) := by
    intro r _ hne1 hne2
    have hr1 : r ≠ r0 := by simp at hne1; exact hne1
    have hr2 : r ≠ r0 + 1 := by simp at hne2; exact hne2
    apply sumRange_congr; intro c _
    unfold vEdge cellAt B' setCell
    by_cases hrz : r = 0
    · subst hrz; simp [hr1]
    · have hrm1 : r - 1 ≠ r0 := by omega
      simp [hrz, hr1, hrm1]
  have houter := sumRange_two_point_update (k := m + 1) (i1 := r0) (i2 := r0 + 1)
    (f := fun r => sumRange n (fun c => vEdge m n B r c))
    (g := fun r => sumRange n (fun c => vEdge m n B' r c))
    (by omega) (by omega) (by simp) hrow_other
  have hcol_r0 : forall c, c < n -> c != c0 -> vEdge m n B r0 c = vEdge m n B' r0 c := by
    intro c _ hne
    have hcne : c ≠ c0 := by simp at hne; exact hne
    unfold vEdge cellAt B' setCell
    simp [hcne]
  have hcol_r1 : forall c, c < n -> c != c0 -> vEdge m n B (r0 + 1) c = vEdge m n B' (r0 + 1) c := by
    intro c _ hne
    have hcne : c ≠ c0 := by simp at hne; exact hne
    unfold vEdge cellAt B' setCell
    simp [hcne]
  have hin0 := sumRange_point_update (k := n) (idx := c0)
    (f := fun c => vEdge m n B r0 c) (g := fun c => vEdge m n B' r0 c) hc0 hcol_r0
  have hin1 := sumRange_point_update (k := n) (idx := c0)
    (f := fun c => vEdge m n B (r0 + 1) c) (g := fun c => vEdge m n B' (r0 + 1) c) hc0 hcol_r1
  have hup : vEdge m n B' r0 c0 + 2 * b2n (if r0 = 0 then false else cellAt m n B (r0 - 1) c0) =
      vEdge m n B r0 c0 + 1 := by
    unfold vEdge
    have hcB : cellAt m n B r0 c0 = false := by simp [cellAt, hr0, hc0, hfalse]
    have hcB' : cellAt m n B' r0 c0 = true := by simp [cellAt, hr0, hc0, B', setCell]
    have hnb : (if r0 = 0 then false else cellAt m n B' (r0 - 1) c0) =
               (if r0 = 0 then false else cellAt m n B (r0 - 1) c0) := by
      by_cases h0 : r0 = 0
      · simp [h0]
      · have hne : r0 - 1 ≠ r0 := by omega
        simp [h0, cellAt, B', setCell, hne]
    rw [hcB, hcB', hnb]
    exact edge_flip_left _
  have hdown : vEdge m n B' (r0 + 1) c0 + 2 * b2n (cellAt m n B (r0 + 1) c0) =
      vEdge m n B (r0 + 1) c0 + 1 := by
    unfold vEdge
    have hne : r0 + 1 ≠ 0 := by omega
    have hsub : r0 + 1 - 1 = r0 := by omega
    have hcB : cellAt m n B r0 c0 = false := by simp [cellAt, hr0, hc0, hfalse]
    have hcB' : cellAt m n B' r0 c0 = true := by simp [cellAt, hr0, hc0, B', setCell]
    have hnb : cellAt m n B' (r0 + 1) c0 = cellAt m n B (r0 + 1) c0 := by
      simp [cellAt, B', setCell]
    simp only [hne, ite_false, hsub, hcB, hcB', hnb]
    exact edge_flip_right _
  dsimp only [B'] at houter hin0 hin1 hup hdown
  omega

theorem perim_add_cell_exact {m n r0 c0 : Nat} {B : GridState}
    (hr0 : r0 < m) (hc0 : c0 < n) (hfalse : B r0 c0 = false) :
    perim m n (setCell B r0 c0) + 2 * burnedDeg m n B r0 c0 = perim m n B + 4 := by
  unfold perim burnedDeg
  have hH := perimH_add_cell hr0 hc0 hfalse
  have hV := perimV_add_cell hr0 hc0 hfalse
  omega

theorem perim_add_seed_le (m n r0 c0 : Nat) (B : GridState) :
    perim m n (setCell B r0 c0) <= perim m n B + 4 := by
  by_cases hrc : r0 < m ∧ c0 < n
  · cases hB : B r0 c0
    · have h := perim_add_cell_exact hrc.1 hrc.2 hB
      omega
    · have heq : perim m n (setCell B r0 c0) = perim m n B := by
        apply perim_congr; intro r c _ _
        unfold setCell
        by_cases h : r = r0 ∧ c = c0
        · simp [h, hB]
        · simp [h]
      omega
  · have heq : perim m n (setCell B r0 c0) = perim m n B := by
      apply perim_congr; intro r c hr hc
      unfold setCell
      have hne : ¬(r = r0 ∧ c = c0) := by intro h; exact hrc ⟨h.1 ▸ hr, h.2 ▸ hc⟩
      simp [hne]
    omega

theorem perim_add_cell_le_of_deg_ge_2 {m n r0 c0 : Nat} {B : GridState}
    (hdeg : 2 <= burnedDeg m n B r0 c0) :
    perim m n (setCell B r0 c0) <= perim m n B := by
  by_cases hrc : r0 < m ∧ c0 < n
  · cases hB : B r0 c0
    · have h := perim_add_cell_exact hrc.1 hrc.2 hB
      omega
    · have heq : perim m n (setCell B r0 c0) = perim m n B := by
        apply perim_congr; intro r c _ _
        unfold setCell
        by_cases h : r = r0 ∧ c = c0
        · simp [h, hB]
        · simp [h]
      omega
  · have heq : perim m n (setCell B r0 c0) = perim m n B := by
      apply perim_congr; intro r c hr hc
      unfold setCell
      have hne : ¬(r = r0 ∧ c = c0) := by intro h; exact hrc ⟨h.1 ▸ hr, h.2 ▸ hc⟩
      simp [hne]
    omega

/-! ## Part 2: 2-Bootstrap Automatic Spread & Universal Perimeter Lower Bound -/

def StateLe (B1 B2 : GridState) : Prop :=
  forall r c, B1 r c = true -> B2 r c = true

private theorem b2n_mono {a b : Bool} (h : a = true -> b = true) : b2n a <= b2n b := by
  cases a with
  | false => simp [b2n]
  | true => simp [b2n, h rfl]

theorem burnedDeg_mono {m n r c : Nat} {B1 B2 : GridState} (hle : StateLe B1 B2) :
    burnedDeg m n B1 r c <= burnedDeg m n B2 r c := by
  unfold burnedDeg
  have hc : forall r' c', cellAt m n B1 r' c' = true -> cellAt m n B2 r' c' = true := by
    intro r' c' h
    unfold cellAt at h ⊢
    by_cases hrc : r' < m ∧ c' < n
    · simp [hrc] at h ⊢; exact hle r' c' h
    · simp [hrc] at h
  have h1 : b2n (if c = 0 then false else cellAt m n B1 r (c - 1)) <=
            b2n (if c = 0 then false else cellAt m n B2 r (c - 1)) := by
    by_cases h0 : c = 0
    · simp [h0]
    · simp only [h0, ite_false]; exact b2n_mono (hc r (c - 1))
  have h2 : b2n (cellAt m n B1 r (c + 1)) <= b2n (cellAt m n B2 r (c + 1)) :=
    b2n_mono (hc r (c + 1))
  have h3 : b2n (if r = 0 then false else cellAt m n B1 (r - 1) c) <=
            b2n (if r = 0 then false else cellAt m n B2 (r - 1) c) := by
    by_cases h0 : r = 0
    · simp [h0]
    · simp only [h0, ite_false]; exact b2n_mono (hc (r - 1) c)
  have h4 : b2n (cellAt m n B1 (r + 1) c) <= b2n (cellAt m n B2 (r + 1) c) :=
    b2n_mono (hc (r + 1) c)
  omega

def applyAutoList (m n : Nat) (B0 : GridState) : List (Nat × Nat) -> GridState -> GridState
  | [], B => B
  | (r, c) :: rest, B =>
    let B' := if 2 <= burnedDeg m n B0 r c then setCell B r c else B
    applyAutoList m n B0 rest B'

private theorem stateLe_setCell (B : GridState) (r0 c0 : Nat) : StateLe B (setCell B r0 c0) := by
  intro r c h; unfold setCell
  by_cases hrc : r = r0 ∧ c = c0 <;> simp [hrc, h]

private theorem stateLe_trans {B1 B2 B3 : GridState} (h12 : StateLe B1 B2) (h23 : StateLe B2 B3) :
    StateLe B1 B3 := fun r c h => h23 r c (h12 r c h)

theorem perim_applyAutoList_le (m n : Nat) (B0 : GridState) (cs : List (Nat × Nat))
    (B : GridState) (hle : StateLe B0 B) :
    perim m n (applyAutoList m n B0 cs B) <= perim m n B := by
  induction cs generalizing B with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    rcases p with ⟨r, c⟩
    simp only [applyAutoList]
    by_cases hd : 2 <= burnedDeg m n B0 r c
    · simp only [hd, ite_true]
      have hdegB : 2 <= burnedDeg m n B r c := Nat.le_trans hd (burnedDeg_mono hle)
      have hstep : perim m n (setCell B r c) <= perim m n B := perim_add_cell_le_of_deg_ge_2 hdegB
      have hle' : StateLe B0 (setCell B r c) := stateLe_trans hle (stateLe_setCell B r c)
      exact Nat.le_trans (ih (setCell B r c) hle') hstep
    · simp only [hd, ite_false]
      exact ih B hle

private theorem applyAutoList_spec (m n : Nat) (B0 : GridState) (cs : List (Nat × Nat))
    (B : GridState) (r c : Nat) :
    applyAutoList m n B0 cs B r c =
      if ((r, c) ∈ cs ∧ 2 <= burnedDeg m n B0 r c) then true else B r c := by
  induction cs generalizing B with
  | nil => simp [applyAutoList]
  | cons p rest ih =>
    rcases p with ⟨r0, c0⟩
    simp only [applyAutoList]
    rw [ih]
    by_cases hrc : (r, c) = (r0, c0)
    · cases hrc
      by_cases hd : 2 <= burnedDeg m n B0 r c
      · simp [hd, setCell]
      · simp [hd]
    · have hne : ¬(r = r0 ∧ c = c0) := by intro h; exact hrc (Prod.ext h.1 h.2)
      by_cases hd : 2 <= burnedDeg m n B0 r0 c0
      · simp [hd, hrc, setCell, hne]
      · simp [hd, hrc]

def rowCells (r : Nat) : Nat -> List (Nat × Nat)
  | 0 => []
  | k + 1 => (r, k) :: rowCells r k

def allGridCells : Nat -> Nat -> List (Nat × Nat)
  | 0, _ => []
  | m + 1, n => rowCells m n ++ allGridCells m n

private theorem mem_rowCells {r c n : Nat} (hc : c < n) : (r, c) ∈ rowCells r n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [rowCells, List.mem_cons]
    by_cases h : c = n
    · left; rw [h]
    · right; exact ih (by omega)

private theorem mem_allGridCells {r c m n : Nat} (hr : r < m) (hc : c < n) :
    (r, c) ∈ allGridCells m n := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [allGridCells, List.mem_append]
    by_cases h : r = m
    · left; rw [h]; exact mem_rowCells hc
    · right; exact ih (by omega)

def autoSpread (m n : Nat) (B : GridState) : GridState :=
  fun r c => if 2 <= burnedDeg m n B r c then true else B r c

theorem perim_autoSpread_le (m n : Nat) (B : GridState) :
    perim m n (autoSpread m n B) <= perim m n B := by
  have heq : perim m n (autoSpread m n B) = perim m n (applyAutoList m n B (allGridCells m n) B) := by
    apply perim_congr; intro r c hr hc
    rw [applyAutoList_spec]
    have hmem : (r, c) ∈ allGridCells m n := mem_allGridCells hr hc
    simp [autoSpread, hmem]
  rw [heq]
  exact perim_applyAutoList_le m n B (allGridCells m n) B (fun _ _ h => h)

def burnRound (m n : Nat) (B : GridState) (optSeed : Option (Nat × Nat)) : GridState :=
  let B1 := autoSpread m n B
  match optSeed with
  | none => B1
  | some (r, c) => setCell B1 r c

theorem perim_burnRound_le (m n : Nat) (B : GridState) (optSeed : Option (Nat × Nat)) :
    perim m n (burnRound m n B optSeed) <= perim m n B + 4 := by
  unfold burnRound
  have hsp : perim m n (autoSpread m n B) <= perim m n B := perim_autoSpread_le m n B
  cases optSeed with
  | none => dsimp only; omega
  | some p =>
    rcases p with ⟨r, c⟩
    dsimp only
    have hseed := perim_add_seed_le m n r c (autoSpread m n B)
    omega

def run2Burning (m n : Nat) : List (Option (Nat × Nat)) -> GridState
  | [] => fun _ _ => false
  | optSeed :: rest => burnRound m n (run2Burning m n rest) optSeed

theorem perim_run2Burning_le (m n : Nat) (seeds : List (Option (Nat × Nat))) :
    perim m n (run2Burning m n seeds) <= 4 * seeds.length := by
  induction seeds with
  | nil =>
    simp only [run2Burning, List.length_nil, Nat.mul_zero]
    rw [perim_empty]
    exact Nat.le_refl 0
  | cons s rest ih =>
    simp only [run2Burning, List.length_cons]
    have hstep := perim_burnRound_le m n (run2Burning m n rest) s
    omega

/-- Universal 2-bootstrap perimeter lower bound for 2-burning of `P_m □ P_n`:
    For ALL `m >= 1, n >= 1` and ANY sequence of `T` rounds (with `seeds` stored
    in reverse chronological order for structural recursion) that burns every
    vertex of `P_m □ P_n`, we have `m + n <= 2 * T`, i.e.,
    `b_2(P_m □ P_n) >= ceil((m + n) / 2)`. -/
theorem two_burning_perimeter_lower_bound (m n : Nat) (hm : 1 <= m) (hn : 1 <= n)
    (seeds : List (Option (Nat × Nat)))
    (hfull : forall r c, r < m -> c < n -> run2Burning m n seeds r c = true) :
    m + n <= 2 * seeds.length := by
  have h1 : perim m n (run2Burning m n seeds) = perim m n (fun _ _ => true) :=
    perim_congr (fun r c hr hc => hfull r c hr hc)
  have h2 : perim m n (fun _ _ => true) = 2 * m + 2 * n := perim_full m n hm hn
  have h3 : perim m n (run2Burning m n seeds) <= 4 * seeds.length :=
    perim_run2Burning_le m n seeds
  omega

/-! ## Part 3: O(1)-Per-Round Bitwise Simulator & Certified New n=8 Column Witnesses -/

def colMask (m n c0 : Nat) : Nat :=
  let rec go : Nat -> Nat -> Nat
    | 0, acc => acc
    | r + 1, acc => go r (acc ||| (1 <<< (r * n + c0)))
  go m 0

def bitwiseSpread (n fullMask notLeftMask notRightMask mask : Nat) : Nat :=
  let fromRight := (mask >>> 1) &&& notRightMask
  let fromLeft  := (mask <<< 1) &&& notLeftMask
  let fromDown  := mask >>> n
  let fromUp    := (mask <<< n) &&& fullMask
  let ge2 :=
    (fromRight &&& fromLeft) ||| (fromRight &&& fromDown) ||| (fromRight &&& fromUp) |||
    (fromLeft  &&& fromDown) ||| (fromLeft  &&& fromUp)   ||| (fromDown  &&& fromUp)
  mask ||| ge2

def runBitwise (m n fullMask notLeftMask notRightMask : Nat) : Nat -> List (Option (Nat × Nat)) -> Nat
  | mask, [] => mask
  | mask, optSeed :: rest =>
    let m1 := bitwiseSpread n fullMask notLeftMask notRightMask mask
    let m2 := match optSeed with
      | none => m1
      | some (r, c) => if r < m && c < n then m1 ||| (1 <<< (r * n + c)) else m1
    runBitwise m n fullMask notLeftMask notRightMask m2 rest

def sim2BurningBitmask (m n : Nat) (chronoSeeds : List (Option (Nat × Nat))) : Bool :=
  let fullMask := (1 <<< (m * n)) - 1
  let notLeftMask  := fullMask ^^^ colMask m n 0
  let notRightMask := fullMask ^^^ colMask m n (n - 1)
  runBitwise m n fullMask notLeftMask notRightMask 0 chronoSeeds == fullMask

theorem witness_P1xP8_le_5 :
    sim2BurningBitmask 1 8 [some (0,2), some (0,4), some (0,6), some (0,0), some (0,7)] = true := rfl

theorem witness_P2xP8_le_7 :
    sim2BurningBitmask 2 8 [some (0,2), some (0,4), some (1,5), some (1,1), some (0,7), some (0,0), some (1,7)] = true := rfl

theorem witness_P3xP8_le_8 :
    sim2BurningBitmask 3 8 [some (1,1), some (0,2), some (1,5), some (2,6), some (2,3), some (0,7), some (1,0), some (2,0)] = true := rfl

theorem witness_P4xP8_le_9 :
    sim2BurningBitmask 4 8 [some (1,3), some (2,2), some (1,0), some (3,4), some (1,6), some (0,2), some (0,7), some (3,7), some (3,6)] = true := rfl

theorem witness_P5xP8_le_10 :
    sim2BurningBitmask 5 8 [some (2,3), some (3,6), some (3,4), some (1,4), some (1,1), some (0,7), some (0,0), some (4,4), some (4,0), some (4,7)] = true := rfl

theorem witness_P6xP8_le_11 :
    sim2BurningBitmask 6 8 [some (2,1), some (5,5), some (3,3), some (3,0), some (4,4), some (0,1), some (2,6), some (1,6), some (3,7), some (0,5), some (0,7)] = true := rfl

theorem witness_P7xP8_le_12 :
    sim2BurningBitmask 7 8 [some (2,2), some (3,3), some (1,4), some (6,4), some (4,5), some (1,0), some (0,6), some (3,6), some (0,1), some (4,7), some (1,7), some (6,0)] = true := rfl

#print axioms two_burning_perimeter_lower_bound
#print axioms witness_P7xP8_le_12

def rowSpread8 (up cur dn : Nat) : Nat :=
  let fl := (cur <<< 1) &&& 254
  let fr := cur >>> 1
  let ge2 := (fl &&& fr) ||| (fl &&& up) ||| (fl &&& dn) ||| (fr &&& up) ||| (fr &&& dn) ||| (up &&& dn)
  cur ||| ge2

def spreadRows8 (rows : List Nat) : List Nat :=
  match rows with
  | [r0, r1, r2, r3, r4, r5, r6, r7] =>
    [rowSpread8 0 r0 r1, rowSpread8 r0 r1 r2, rowSpread8 r1 r2 r3, rowSpread8 r2 r3 r4,
     rowSpread8 r3 r4 r5, rowSpread8 r4 r5 r6, rowSpread8 r5 r6 r7, rowSpread8 r6 r7 0]
  | _ => rows

def setRowBit8 (rows : List Nat) (r c : Nat) : List Nat :=
  rows.mapIdx (fun i v => if i == r then v ||| (1 <<< c) else v)

def runRows8 : List Nat -> List (Option (Nat × Nat)) -> List Nat
  | rows, [] => rows
  | rows, optSeed :: rest =>
    let r1 := spreadRows8 rows
    let r2 := match optSeed with
      | none => r1
      | some (r, c) => setRowBit8 r1 r c
    runRows8 r2 rest

def sim2Burning8x8 (chronoSeeds : List (Option (Nat × Nat))) : Bool :=
  runRows8 [0, 0, 0, 0, 0, 0, 0, 0] chronoSeeds == [255, 255, 255, 255, 255, 255, 255, 255]

theorem witness_P8xP8_le_14 :
    sim2Burning8x8 [some (1,3), some (2,2), some (6,5), some (3,4), some (4,5), some (2,6), some (0,4), some (3,0), some (7,5), some (7,7), some (6,7), some (7,0), some (0,7), some (2,7)] = true := rfl

#print axioms witness_P8xP8_le_14

end Grid2Burning
