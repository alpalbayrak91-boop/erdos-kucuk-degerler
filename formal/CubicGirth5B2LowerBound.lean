/-!
# End-to-End Pure-Init Lean 4 Proof of `4 * T >= N + 10` and `4 * T >= N + 8` for Girth >= 5 Cubic Graphs

## What this file proves (Pure-Init Lean 4.36.0, `--trust=0 -DwarningAsError=true`, zero Mathlib)
For ANY finite simple 3-regular graph `G : CubicGraph N` (`1 <= N`) of girth `>= 5` (`GirthGe5 G`,
i.e., no triangle `C_3` and no 4-cycle `C_4` on distinct vertices), and ANY valid 2-neighbor
bootstrap burning sequence `seeds : List Nat` that burns all `N` vertices from empty:
1. `cubic_b2_universal_lower_bound`: `N + 6 <= 4 * seeds.length` (for all cubic graphs, any girth).
2. `two_round_final_drop_girth5`: if `B1 = burnRound G B s1` is not yet all-burned and
   `burnRound G B1 s2` finishes burning `G`, then `N + 2 <= potential G B`.
3. `cubic_girth5_b2_four_T_ge_N_plus_ten`: `N + 10 <= 4 * seeds.length`
   (equivalently `N / 4 + 3 <= seeds.length`), proved unconditionally from the operational
   semantics of `runBurning` with zero unproved graph-theoretic hypotheses.
4. `cubic_girth5_b2_four_T_ge_N_plus_eight`: `N + 8 <= 4 * seeds.length` (immediate corollary,
   resolving the `4 * T >= N + 8` girth `>= 5` cubic graph conjecture in the affirmative and
   showing that `4 * T = N + 8` can never occur when girth `>= 5`).
5. `gp_girth5_b2_lower_bound`: for any Generalized Petersen graph `GP(n, k)` (`N = 2 * n`, `1 <= n`)
   of girth `>= 5`, `2 * n + 10 <= 4 * seeds.length` and `n / 2 + 3 <= seeds.length`.

Zero external imports, zero incomplete proofs, zero reflection or boolean-reflection tactics.
-/

namespace CubicGirth5B2LowerBound

/-- Pure boolean test `2 <= k` without reflection tactics. -/
def ge2 : Nat → Bool
  | 0 => false
  | 1 => false
  | _ + 2 => true

theorem ge2_eq_true {k : Nat} : ge2 k = true ↔ 2 ≤ k := by
  cases k with
  | zero => simp [ge2]
  | succ m =>
    cases m with
    | zero => simp [ge2]
    | succ r => simp [ge2]

theorem ge2_eq_false {k : Nat} : ge2 k = false ↔ k < 2 := by
  cases k with
  | zero => simp [ge2]
  | succ m =>
    cases m with
    | zero => simp [ge2]
    | succ r => simp [ge2]

/-- Sum of `f 0 + f 1 + ... + f (k - 1)`. -/
def sumFin (k : Nat) (f : Nat → Nat) : Nat :=
  match k with
  | 0 => 0
  | n + 1 => sumFin n f + f n

theorem sumFin_congr {k : Nat} {f g : Nat → Nat} (h : ∀ i, i < k → f i = g i) :
    sumFin k f = sumFin k g := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumFin_add (k : Nat) (f g : Nat → Nat) :
    sumFin k (fun i => f i + g i) = sumFin k f + sumFin k g := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    omega

theorem sumFin_le {k : Nat} {f g : Nat → Nat} (h : ∀ i, i < k → f i ≤ g i) :
    sumFin k f ≤ sumFin k g := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumFin_zero (k : Nat) : sumFin k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih]

theorem sumFin_const (k c : Nat) : sumFin k (fun _ => c) = k * c := by
  induction k with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin, ih, Nat.succ_mul]

theorem sumFin_mul_left (k c : Nat) (f : Nat → Nat) :
    sumFin k (fun i => c * f i) = c * sumFin k f := by
  induction k with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Nat.mul_add]

theorem sumFin_comm (k1 k2 : Nat) (f : Nat → Nat → Nat) :
    sumFin k1 (fun i => sumFin k2 (fun j => f i j)) =
    sumFin k2 (fun j => sumFin k1 (fun i => f i j)) := by
  induction k1 with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero k2).symm
  | succ m ih =>
    simp only [sumFin, ih]
    exact (sumFin_add k2 (fun j => sumFin m (fun i => f i j)) (fun j => f m j)).symm

theorem sumFin_point_update {k w : Nat} (hw : w < k) (f : Nat → Nat) (val : Nat) :
    sumFin k (fun i => if i = w then val else f i) + f w = sumFin k f + val := by
  induction k with
  | zero => omega
  | succ n ih =>
    simp only [sumFin]
    by_cases hwn : n = w
    · subst hwn
      have hcong : sumFin n (fun i => if i = n then val else f i) = sumFin n f :=
        sumFin_congr (fun i hi => by simp [Nat.ne_of_lt hi])
      rw [hcong]
      simp only [ite_true]
      omega
    · have hwlt : w < n := by omega
      have hih := ih hwlt
      simp only [hwn, ite_false]
      omega

theorem sumFin_bool_pos_exists {k : Nat} {P : Nat → Bool}
    (h : 1 ≤ sumFin k (fun i => if P i then 1 else 0)) :
    ∃ i, i < k ∧ P i = true := by
  induction k with
  | zero => simp [sumFin] at h
  | succ m ih =>
    simp only [sumFin] at h
    cases hPm : P m with
    | false =>
      simp [hPm] at h
      rcases ih h with ⟨i, hi, hPi⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hPi⟩
    | true =>
      exact ⟨m, Nat.lt_succ_self m, hPm⟩

theorem sumFin_bool_ge_two_exists_pair {k : Nat} {P : Nat → Bool}
    (h : 2 ≤ sumFin k (fun i => if P i then 1 else 0)) :
    ∃ i j, i < j ∧ j < k ∧ P i = true ∧ P j = true := by
  induction k with
  | zero => simp [sumFin] at h
  | succ m ih =>
    simp only [sumFin] at h
    cases hPm : P m with
    | false =>
      simp [hPm] at h
      rcases ih h with ⟨i, j, hij, hjm, hPi, hPj⟩
      exact ⟨i, j, hij, Nat.lt_succ_of_lt hjm, hPi, hPj⟩
    | true =>
      simp [hPm] at h
      rcases sumFin_bool_pos_exists h with ⟨i, him, hPi⟩
      exact ⟨i, m, him, Nat.lt_succ_self m, hPi, hPm⟩

theorem sumFin_bool_pos_of_mem {k a : Nat} {P : Nat → Bool}
    (hak : a < k) (ha : P a = true) :
    1 ≤ sumFin k (fun i => if P i then 1 else 0) := by
  induction k with
  | zero => omega
  | succ m ih =>
    simp only [sumFin]
    by_cases ham : a = m
    · subst ham; simp [ha]
    · have hlt : a < m := by omega
      have h1 := ih hlt
      omega

theorem sumFin_bool_ge_two_of_pair {k a b : Nat} {P : Nat → Bool}
    (hab : a < b) (hbk : b < k) (ha : P a = true) (hb : P b = true) :
    2 ≤ sumFin k (fun i => if P i then 1 else 0) := by
  induction k with
  | zero => omega
  | succ m ih =>
    simp only [sumFin]
    by_cases hbm : b = m
    · subst hbm
      have h1 := sumFin_bool_pos_of_mem (P := P) hab ha
      simp [hb]
      omega
    · have hlt : b < m := by omega
      have h2 := ih hlt
      omega

/-- A finite simple 3-regular graph on `{0, ..., N - 1}`. -/
structure CubicGraph (N : Nat) where
  adj : Nat → Nat → Bool
  symm : ∀ u v, u < N → v < N → adj u v = adj v u
  irrefl : ∀ u, u < N → adj u u = false
  deg3 : ∀ u, u < N → sumFin N (fun v => if adj u v then 1 else 0) = 3

/-- Standard girth `>= 5` hypothesis: no 3-cycle and no 4-cycle on pairwise distinct vertices. -/
structure GirthGe5 {N : Nat} (G : CubicGraph N) : Prop where
  no_c3 : ∀ a b c, a < N → b < N → c < N →
    a ≠ b → b ≠ c → a ≠ c →
    G.adj a b = true → G.adj b c = true → G.adj a c = false
  no_c4 : ∀ a b c d, a < N → b < N → c < N → d < N →
    a ≠ b → b ≠ c → c ≠ d → d ≠ a → a ≠ c → b ≠ d →
    G.adj a b = true → G.adj b c = true → G.adj c d = true → G.adj d a = false

theorem CubicGraph.adj_ne {N : Nat} (G : CubicGraph N) {u v : Nat}
    (hu : u < N) (hadj : G.adj u v = true) : u ≠ v := by
  intro heq
  subst heq
  rw [G.irrefl u hu] at hadj
  cases hadj

theorem GirthGe5.no_triangle {N : Nat} {G : CubicGraph N} (hg : GirthGe5 G)
    {a b c : Nat} (ha : a < N) (hb : b < N) (hc : c < N)
    (hab : G.adj a b = true) (hbc : G.adj b c = true) : G.adj a c = false := by
  by_cases hac : a = c
  · subst hac; exact G.irrefl a ha
  · exact hg.no_c3 a b c ha hb hc (G.adj_ne ha hab) (G.adj_ne hb hbc) hac hab hbc

theorem GirthGe5.no_quad {N : Nat} {G : CubicGraph N} (hg : GirthGe5 G)
    {a b c d : Nat} (ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N)
    (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.adj a b = true) (hbc : G.adj b c = true) (hcd : G.adj c d = true) :
    G.adj d a = false := by
  cases hda : G.adj d a with
  | false => rfl
  | true =>
    have hf := hg.no_c4 a b c d ha hb hc hd
      (G.adj_ne ha hab) (G.adj_ne hb hbc) (G.adj_ne hc hcd) (G.adj_ne hd hda)
      hac hbd hab hbc hcd
    rw [hf] at hda
    cases hda

def cardB (N : Nat) (B : Nat → Bool) : Nat :=
  sumFin N (fun u => if B u then 1 else 0)

def degIn {N : Nat} (G : CubicGraph N) (B : Nat → Bool) (u : Nat) : Nat :=
  sumFin N (fun v => if B v && G.adj u v then 1 else 0)

def twoEdgesIn {N : Nat} (G : CubicGraph N) (B : Nat → Bool) : Nat :=
  sumFin N (fun u => if B u then degIn G B u else 0)

theorem cardB_congr {N : Nat} {B1 B2 : Nat → Bool} (h : ∀ u, u < N → B1 u = B2 u) :
    cardB N B1 = cardB N B2 := by
  unfold cardB
  exact sumFin_congr (fun u hu => by rw [h u hu])

theorem degIn_congr {N : Nat} (G : CubicGraph N) {B1 B2 : Nat → Bool}
    (h : ∀ v, v < N → B1 v = B2 v) (u : Nat) : degIn G B1 u = degIn G B2 u := by
  unfold degIn
  apply sumFin_congr
  intro v hv
  rw [h v hv]

theorem twoEdgesIn_congr {N : Nat} (G : CubicGraph N) {B1 B2 : Nat → Bool}
    (h : ∀ u, u < N → B1 u = B2 u) : twoEdgesIn G B1 = twoEdgesIn G B2 := by
  unfold twoEdgesIn
  exact sumFin_congr (fun u hu => by rw [h u hu, degIn_congr G h u])

theorem degIn_le_three {N : Nat} (G : CubicGraph N) (B : Nat → Bool) {u : Nat} (hu : u < N) :
    degIn G B u ≤ 3 := by
  have hle : degIn G B u ≤ sumFin N (fun v => if G.adj u v then 1 else 0) := by
    apply sumFin_le
    intro v _
    cases B v <;> cases G.adj u v <;> simp
  rw [G.deg3 u hu] at hle
  exact hle

theorem degIn_all {N : Nat} (G : CubicGraph N) {u : Nat} (hu : u < N) :
    degIn G (fun _ => true) u = 3 := by
  unfold degIn
  have hcong : sumFin N (fun v => if true && G.adj u v then 1 else 0) =
      sumFin N (fun v => if G.adj u v then 1 else 0) :=
    sumFin_congr (fun _ _ => by simp)
  rw [hcong, G.deg3 u hu]

theorem degIn_mono {N : Nat} (G : CubicGraph N) {B1 B2 : Nat → Bool}
    (hsub : ∀ v, v < N → B1 v = true → B2 v = true) (u : Nat) :
    degIn G B1 u ≤ degIn G B2 u := by
  apply sumFin_le
  intro v hv
  cases h1 : B1 v with
  | false => simp
  | true => simp [hsub v hv h1]

theorem twoEdgesIn_le_three_card {N : Nat} (G : CubicGraph N) (B : Nat → Bool) :
    twoEdgesIn G B ≤ 3 * cardB N B := by
  unfold twoEdgesIn cardB
  rw [← sumFin_mul_left]
  apply sumFin_le
  intro u hu
  cases B u with
  | false => exact Nat.le_refl 0
  | true =>
    simp only [ite_true, Nat.mul_one]
    exact degIn_le_three G B hu

/-- Edge-cut potential `P(B) = 4 * |B| - 2 * |E(B)|`. -/
def potential {N : Nat} (G : CubicGraph N) (B : Nat → Bool) : Nat :=
  4 * cardB N B - twoEdgesIn G B

def insertV (B : Nat → Bool) (w : Nat) : Nat → Bool :=
  fun u => if u = w then true else B u

theorem cardB_insert {N w : Nat} (hw : w < N) (B : Nat → Bool) (hBw : B w = false) :
    cardB N (insertV B w) = cardB N B + 1 := by
  unfold cardB insertV
  have h := sumFin_point_update hw (fun u => if B u then 1 else 0) 1
  have hcong : sumFin N (fun u => if (if u = w then true else B u) then 1 else 0) =
      sumFin N (fun u => if u = w then 1 else if B u then 1 else 0) := by
    apply sumFin_congr; intro u _; by_cases huw : u = w <;> simp [huw]
  rw [hcong]
  simp only [hBw, Bool.false_eq_true, ite_false, Nat.add_zero] at h
  exact h

theorem degIn_insert_of_ne {N w : Nat} (G : CubicGraph N) (B : Nat → Bool)
    (hw : w < N) (hBw : B w = false) {u : Nat} (_hu : u < N) :
    degIn G (insertV B w) u = degIn G B u + (if G.adj u w then 1 else 0) := by
  unfold degIn insertV
  have h := sumFin_point_update hw (fun v => if B v && G.adj u v then 1 else 0)
    (if G.adj u w then 1 else 0)
  have hcong : sumFin N (fun v => if (if v = w then true else B v) && G.adj u v then 1 else 0) =
      sumFin N (fun v => if v = w then (if G.adj u w then 1 else 0)
                         else if B v && G.adj u v then 1 else 0) := by
    apply sumFin_congr; intro v _; by_cases hvw : v = w <;> simp [hvw]
  rw [hcong]
  simp only [hBw, Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero] at h
  exact h

theorem twoEdgesIn_insert {N w : Nat} (G : CubicGraph N) (B : Nat → Bool)
    (hw : w < N) (hBw : B w = false) :
    twoEdgesIn G (insertV B w) = twoEdgesIn G B + 2 * degIn G B w := by
  unfold twoEdgesIn
  have h1 : sumFin N (fun u => if insertV B w u then degIn G (insertV B w) u else 0) =
      sumFin N (fun u => if u = w then degIn G B w
                         else if B u then degIn G B u + (if G.adj u w then 1 else 0) else 0) := by
    apply sumFin_congr
    intro u hu
    by_cases huw : u = w
    · subst huw
      simp only [insertV, ite_true]
      rw [degIn_insert_of_ne G B hw hBw hu, G.irrefl u hu]
      simp
    · simp only [insertV, huw, ite_false]
      cases B u with
      | false => rfl
      | true => exact degIn_insert_of_ne G B hw hBw hu
  rw [h1]
  have hpt := sumFin_point_update hw
    (fun u => if B u then degIn G B u + (if G.adj u w then 1 else 0) else 0)
    (degIn G B w)
  simp only [hBw, Bool.false_eq_true, ite_false, Nat.add_zero] at hpt
  rw [hpt]
  have hsplit : sumFin N (fun u => if B u then degIn G B u + (if G.adj u w then 1 else 0) else 0) =
      sumFin N (fun u => (if B u then degIn G B u else 0) + (if B u && G.adj w u then 1 else 0)) := by
    apply sumFin_congr
    intro u hu
    cases B u with
    | false => simp
    | true => simp [G.symm u w hu hw]
  rw [hsplit, sumFin_add]
  change (twoEdgesIn G B + degIn G B w) + degIn G B w = twoEdgesIn G B + 2 * degIn G B w
  omega

theorem potential_insert {N w : Nat} (G : CubicGraph N) (B : Nat → Bool)
    (hw : w < N) (hBw : B w = false) :
    potential G (insertV B w) + 2 * degIn G B w = potential G B + 4 := by
  unfold potential
  have hc := cardB_insert hw B hBw
  have he := twoEdgesIn_insert G B hw hBw
  have hle1 := twoEdgesIn_le_three_card G B
  have hle2 := twoEdgesIn_le_three_card G (insertV B w)
  omega

theorem potential_empty {N : Nat} (G : CubicGraph N) :
    potential G (fun _ => false) = 0 := by
  unfold potential cardB twoEdgesIn
  have hc1 : sumFin N (fun _ => if false = true then 1 else 0) = sumFin N (fun _ => 0) :=
    sumFin_congr (fun _ _ => rfl)
  have he1 : sumFin N (fun u => if false = true then degIn G (fun _ => false) u else 0) =
      sumFin N (fun _ => 0) :=
    sumFin_congr (fun _ _ => rfl)
  rw [hc1, he1, sumFin_zero]

theorem potential_all {N : Nat} (G : CubicGraph N) :
    potential G (fun _ => true) = N := by
  unfold potential cardB twoEdgesIn
  have hc1 : sumFin N (fun _ => if true = true then 1 else 0) = sumFin N (fun _ => 1) :=
    sumFin_congr (fun _ _ => rfl)
  have he1 : sumFin N (fun u => if true = true then degIn G (fun _ => true) u else 0) =
      sumFin N (fun _ => 3) :=
    sumFin_congr (fun u hu => by simp [degIn_all G hu])
  rw [hc1, he1, sumFin_const, sumFin_const]
  omega

theorem potential_congr {N : Nat} (G : CubicGraph N) {B1 B2 : Nat → Bool}
    (h : ∀ u, u < N → B1 u = B2 u) : potential G B1 = potential G B2 := by
  unfold potential
  rw [cardB_congr h, twoEdgesIn_congr G h]

/-- Complement identities: `P(B) + 2 * |E(V \ B)| = N + 2 * |V \ B|`. -/
theorem cardB_add_compl (N : Nat) (B : Nat → Bool) :
    cardB N B + cardB N (fun u => !B u) = N := by
  unfold cardB
  rw [← sumFin_add]
  have h1 : sumFin N (fun u => (if B u = true then 1 else 0) + (if (!B u) = true then 1 else 0)) =
      sumFin N (fun _ => 1) := by
    apply sumFin_congr
    intro u _
    cases B u <;> rfl
  rw [h1, sumFin_const]
  omega

theorem degIn_add_compl {N : Nat} (G : CubicGraph N) (B : Nat → Bool) {u : Nat} (hu : u < N) :
    degIn G B u + degIn G (fun v => !B v) u = 3 := by
  unfold degIn
  rw [← sumFin_add]
  have h1 : sumFin N (fun v => (if (B v && G.adj u v) = true then 1 else 0) +
      (if ((!B v) && G.adj u v) = true then 1 else 0)) =
      sumFin N (fun v => if G.adj u v = true then 1 else 0) := by
    apply sumFin_congr
    intro v _
    cases B v <;> cases G.adj u v <;> rfl
  rw [h1, G.deg3 u hu]

theorem twoEdgesIn_add_cut {N : Nat} (G : CubicGraph N) (A : Nat → Bool) :
    twoEdgesIn G A + sumFin N (fun u => if A u then degIn G (fun v => !A v) u else 0) =
    3 * cardB N A := by
  unfold twoEdgesIn cardB
  rw [← sumFin_add, ← sumFin_mul_left]
  apply sumFin_congr
  intro u hu
  cases A u with
  | false => rfl
  | true =>
    simp only [ite_true, Nat.mul_one]
    exact degIn_add_compl G A hu

theorem cut_symm {N : Nat} (G : CubicGraph N) (A C : Nat → Bool) :
    sumFin N (fun u => if A u then degIn G C u else 0) =
    sumFin N (fun v => if C v then degIn G A v else 0) := by
  have hL : sumFin N (fun u => if A u then degIn G C u else 0) =
      sumFin N (fun u => sumFin N (fun v => if A u && C v && G.adj u v then 1 else 0)) := by
    apply sumFin_congr
    intro u _
    cases A u with
    | false =>
      have h0 : sumFin N (fun v => if (false && C v && G.adj u v) = true then 1 else 0) =
          sumFin N (fun _ => 0) := sumFin_congr (fun _ _ => by simp)
      rw [h0, sumFin_zero]; simp
    | true =>
      simp only [ite_true]
      unfold degIn
      apply sumFin_congr
      intro v _
      cases C v <;> cases G.adj u v <;> rfl
  have hR : sumFin N (fun v => if C v then degIn G A v else 0) =
      sumFin N (fun v => sumFin N (fun u => if A u && C v && G.adj u v then 1 else 0)) := by
    apply sumFin_congr
    intro v hv
    cases C v with
    | false =>
      have h0 : sumFin N (fun u => if (A u && false && G.adj u v) = true then 1 else 0) =
          sumFin N (fun _ => 0) := sumFin_congr (fun _ _ => by simp)
      rw [h0, sumFin_zero]; simp
    | true =>
      simp only [ite_true]
      unfold degIn
      apply sumFin_congr
      intro u hu
      rw [G.symm v u hv hu]
      cases A u <;> cases G.adj u v <;> rfl
  rw [hL, hR]
  exact sumFin_comm N N (fun u v => if A u && C v && G.adj u v then 1 else 0)

theorem potential_complement_eq {N : Nat} (G : CubicGraph N) (B : Nat → Bool) :
    potential G B + twoEdgesIn G (fun u => !B u) = N + 2 * cardB N (fun u => !B u) := by
  have hc := cardB_add_compl N B
  have hB := twoEdgesIn_add_cut G B
  have hU := twoEdgesIn_add_cut G (fun u => !B u)
  have hU_congr : sumFin N (fun u => if (!B u) = true then degIn G (fun v => !(!B v)) u else 0) =
      sumFin N (fun u => if (!B u) = true then degIn G B u else 0) := by
    apply sumFin_congr
    intro u _
    have hd : degIn G (fun v => !(!B v)) u = degIn G B u :=
      degIn_congr G (fun v _ => Bool.not_not (B v)) u
    rw [hd]
  rw [hU_congr] at hU
  have hsym := cut_symm G B (fun u => !B u)
  have hle := twoEdgesIn_le_three_card G B
  unfold potential
  omega

/-- Simultaneous 2-neighbor passive propagation step (using pure `ge2`). -/
def passiveStep {N : Nat} (G : CubicGraph N) (B : Nat → Bool) : Nat → Bool :=
  fun u => B u || ge2 (degIn G B u)

def passivePrefix {N : Nat} (G : CubicGraph N) (B : Nat → Bool) (k : Nat) : Nat → Bool :=
  fun u => if u < k then passiveStep G B u else B u

theorem passivePrefix_zero {N : Nat} (G : CubicGraph N) (B : Nat → Bool) :
    passivePrefix G B 0 = B := by
  funext u; simp [passivePrefix]

theorem passivePrefix_ge {N : Nat} (G : CubicGraph N) (B : Nat → Bool) :
    ∀ u, u < N → passivePrefix G B N u = passiveStep G B u := by
  intro u hu; simp [passivePrefix, hu]

theorem passivePrefix_le {N : Nat} (G : CubicGraph N) (B : Nat → Bool) :
    ∀ k, k ≤ N → potential G (passivePrefix G B k) ≤ potential G B := by
  intro k hk
  induction k with
  | zero => rw [passivePrefix_zero]; exact Nat.le_refl _
  | succ m ih =>
    have hmN : m < N := hk
    have hih := ih (Nat.le_of_lt hmN)
    cases hBm : B m with
    | true =>
      have hcong : ∀ u, u < N → passivePrefix G B (m + 1) u = passivePrefix G B m u := by
        intro u _
        unfold passivePrefix
        by_cases hum : u = m
        · subst hum; simp [passiveStep, hBm]
        · by_cases h1 : u < m
          · simp [h1, Nat.lt_succ_of_lt h1]
          · have h2 : ¬ u < m + 1 := by omega
            simp [h1, h2]
      rw [potential_congr G hcong]; exact hih
    | false =>
      cases hdeg : ge2 (degIn G B m) with
      | true =>
        have hdeg2 : 2 ≤ degIn G B m := ge2_eq_true.mp hdeg
        have hcong : ∀ u, u < N → passivePrefix G B (m + 1) u = insertV (passivePrefix G B m) m u := by
          intro u _
          unfold passivePrefix insertV
          by_cases hum : u = m
          · subst hum; simp [passiveStep, hBm, hdeg]
          · by_cases h1 : u < m
            · simp [hum, h1, Nat.lt_succ_of_lt h1]
            · have h2 : ¬ u < m + 1 := by omega
              simp [hum, h1, h2]
        rw [potential_congr G hcong]
        have hpmf : passivePrefix G B m m = false := by simp [passivePrefix, hBm]
        have hup := potential_insert G (passivePrefix G B m) hmN hpmf
        have hsub : ∀ v, v < N → B v = true → passivePrefix G B m v = true := by
          intro v _ hBv; unfold passivePrefix; split <;> simp [passiveStep, hBv]
        have hmono := degIn_mono G hsub m
        omega
      | false =>
        have hcong : ∀ u, u < N → passivePrefix G B (m + 1) u = passivePrefix G B m u := by
          intro u _
          unfold passivePrefix
          by_cases hum : u = m
          · subst hum; simp [passiveStep, hBm, hdeg]
          · by_cases h1 : u < m
            · simp [h1, Nat.lt_succ_of_lt h1]
            · have h2 : ¬ u < m + 1 := by omega
              simp [h1, h2]
        rw [potential_congr G hcong]; exact hih

theorem passive_step_le {N : Nat} (G : CubicGraph N) (B : Nat → Bool) :
    potential G (passiveStep G B) ≤ potential G B := by
  rw [← potential_congr G (passivePrefix_ge G B)]
  exact passivePrefix_le G B N (Nat.le_refl N)

def burnRound {N : Nat} (G : CubicGraph N) (B : Nat → Bool) (s : Nat) : Nat → Bool :=
  insertV (passiveStep G B) s

theorem seed_step_le {N : Nat} (G : CubicGraph N) (B : Nat → Bool) {s : Nat} (hs : s < N) :
    potential G (insertV B s) ≤ potential G B + 4 := by
  cases hBs : B s with
  | true =>
    have hcong : ∀ u, u < N → insertV B s u = B u := by
      intro u _; unfold insertV; by_cases hus : u = s <;> simp [hus, hBs]
    rw [potential_congr G hcong]; omega
  | false =>
    have hup := potential_insert G B hs hBs
    omega

theorem burnRound_le {N : Nat} (G : CubicGraph N) (B : Nat → Bool) {s : Nat} (hs : s < N) :
    potential G (burnRound G B s) ≤ potential G B + 4 := by
  unfold burnRound
  have h1 := seed_step_le G (passiveStep G B) hs
  have h2 := passive_step_le G B
  omega

theorem degIn_of_unique_unburned {N w : Nat} (G : CubicGraph N) (B : Nat → Bool)
    (hw : w < N) (hall : ∀ u, u < N → u ≠ w → B u = true) :
    degIn G B w = 3 := by
  have hcong : degIn G B w = sumFin N (fun v => if G.adj w v then 1 else 0) := by
    unfold degIn
    apply sumFin_congr
    intro v hv
    by_cases hvw : v = w
    · subst hvw; simp [G.irrefl v hv]
    · simp [hall v hv hvw]
  rw [hcong, G.deg3 w hw]

/-- Single final-round drop (`N + 2 <= potential G B`) for ANY cubic graph. -/
theorem final_round_drop {N : Nat} (G : CubicGraph N) (B : Nat → Bool) {s : Nat} (hs : s < N)
    (hnotall : ∃ w, w < N ∧ B w = false)
    (hfinish : ∀ u, u < N → burnRound G B s u = true) :
    N + 2 ≤ potential G B := by
  cases hps : passiveStep G B s with
  | false =>
    have hall_other : ∀ u, u < N → u ≠ s → passiveStep G B u = true := by
      intro u hu hus
      have hf := hfinish u hu
      unfold burnRound insertV at hf
      simp [hus] at hf
      exact hf
    have hdeg3 := degIn_of_unique_unburned G (passiveStep G B) hs hall_other
    have hup := potential_insert G (passiveStep G B) hs hps
    have hfin_ins : ∀ u, u < N → insertV (passiveStep G B) s u = true := hfinish
    rw [potential_congr G hfin_ins, potential_all G, hdeg3] at hup
    have hple := passive_step_le G B
    omega
  | true =>
    have hprop_all : ∀ u, u < N → passiveStep G B u = true := by
      intro u hu
      by_cases hus : u = s
      · subst hus; exact hps
      · have hf := hfinish u hu
        unfold burnRound insertV at hf
        simp [hus] at hf
        exact hf
    have hex_max : ∀ k, k ≤ N → (∃ w, w < k ∧ B w = false) →
        ∃ w, w < k ∧ B w = false ∧ (∀ u, w < u → u < k → B u = true) := by
      intro k hk hex
      induction k with
      | zero => rcases hex with ⟨w, hw, _⟩; omega
      | succ m ih =>
        cases hBm : B m with
        | false => exact ⟨m, Nat.lt_succ_self m, hBm, fun u _ _ => by omega⟩
        | true =>
          have hexm : ∃ w, w < m ∧ B w = false := by
            rcases hex with ⟨w, hw, hBw⟩
            have hwm : w ≠ m := by intro heq; subst heq; rw [hBm] at hBw; cases hBw
            exact ⟨w, by omega, hBw⟩
          rcases ih (Nat.le_of_lt hk) hexm with ⟨w, hwm, hBw, hmax⟩
          refine ⟨w, Nat.lt_succ_of_lt hwm, hBw, fun u hu1 hu2 => ?_⟩
          by_cases hum : u = m
          · subst hum; exact hBm
          · exact hmax u hu1 (by omega)
    rcases hex_max N (Nat.le_refl N) hnotall with ⟨w, hwN, hBwf, hmax⟩
    have hprefix_other : ∀ u, u < N → u ≠ w → passivePrefix G B w u = true := by
      intro u hu huw
      unfold passivePrefix
      by_cases hlt : u < w
      · simp only [hlt, ite_true]; exact hprop_all u hu
      · have hgt : w < u := by omega
        simp only [hlt, ite_false]; exact hmax u hgt hu
    have hdeg3 := degIn_of_unique_unburned G (passivePrefix G B w) hwN hprefix_other
    have hpwf : passivePrefix G B w w = false := by simp [passivePrefix, hBwf]
    have hup := potential_insert G (passivePrefix G B w) hwN hpwf
    have hcong_all : ∀ u, u < N → insertV (passivePrefix G B w) w u = true := by
      intro u hu
      unfold insertV
      by_cases huw : u = w
      · simp [huw]
      · simp [huw, hprefix_other u hu huw]
    rw [potential_congr G hcong_all, potential_all G, hdeg3] at hup
    have hle_w := passivePrefix_le G B w (Nat.le_of_lt hwN)
    omega

/-- Max-degree-1 triangle-free bound: if `G[R]` has max degree `<= 1` and `G` is `C_3`-free,
    then `s1` is adjacent to at most one endpoint of every `K_2` in `G[R]`, so
    `2 * |E(R)| + 2 * deg_R(s1) <= 2 * |R|`. -/
theorem maxdeg1_no_c3_bound {N : Nat} (G : CubicGraph N) (hg : GirthGe5 G)
    (R : Nat → Bool) {s1 : Nat} (hs1 : s1 < N)
    (hd1 : ∀ u, u < N → R u = true → degIn G R u ≤ 1) :
    twoEdgesIn G R + 2 * degIn G R s1 ≤ 2 * cardB N R := by
  let f1 : Nat → Nat := fun u =>
    if R u then (if G.adj s1 u then 2 else 0) + degIn G R u else 0
  let f2 : Nat → Nat := fun u =>
    if R u then sumFin N (fun v => if R v && G.adj u v && G.adj s1 v then 1 else 0) else 0
  let f3 : Nat → Nat := fun u =>
    if R u then 2 + (if G.adj s1 u then degIn G R u else 0) else 0
  have hpw : ∀ u, u < N → f1 u + f2 u ≤ f3 u := by
    intro u hu
    dsimp only [f1, f2, f3]
    cases hRu : R u with
    | false => simp
    | true =>
      simp only [ite_true]
      have hdu := hd1 u hu hRu
      cases hs1u : G.adj s1 u with
      | false =>
        simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
        have hf2_le : sumFin N (fun v => if R v && G.adj u v && G.adj s1 v then 1 else 0) ≤
            degIn G R u := by
          unfold degIn
          apply sumFin_le
          intro v _
          cases R v <;> cases G.adj u v <;> cases G.adj s1 v <;> simp
        omega
      | true =>
        simp only [ite_true]
        have hf2_zero : sumFin N (fun v => if R v && G.adj u v && G.adj s1 v then 1 else 0) = 0 := by
          have h0 : sumFin N (fun v => if R v && G.adj u v && G.adj s1 v then 1 else 0) =
              sumFin N (fun _ => 0) := by
            apply sumFin_congr
            intro v hv
            cases huv : G.adj u v with
            | false => simp
            | true =>
              have hnot := hg.no_triangle hs1 hu hv hs1u huv
              simp [hnot]
          rw [h0, sumFin_zero]
        omega
  have hsum_le := sumFin_le hpw
  rw [sumFin_add] at hsum_le
  have hf1_eq : sumFin N f1 = 2 * degIn G R s1 + twoEdgesIn G R := by
    dsimp only [f1]
    have hsplit : sumFin N (fun u => if R u then (if G.adj s1 u then 2 else 0) + degIn G R u else 0) =
        sumFin N (fun u => (2 * (if R u && G.adj s1 u then 1 else 0)) +
                           (if R u then degIn G R u else 0)) := by
      apply sumFin_congr
      intro u _
      cases R u <;> cases G.adj s1 u <;> rfl
    rw [hsplit, sumFin_add, sumFin_mul_left]
    rfl
  have hf2_eq : sumFin N f2 =
      sumFin N (fun v => if R v then (if G.adj s1 v then degIn G R v else 0) else 0) := by
    dsimp only [f2]
    have hL : sumFin N (fun u => if R u then
        sumFin N (fun v => if R v && G.adj u v && G.adj s1 v then 1 else 0) else 0) =
        sumFin N (fun u => sumFin N (fun v =>
          if R u && R v && G.adj u v && G.adj s1 v then 1 else 0)) := by
      apply sumFin_congr
      intro u _
      cases R u with
      | false =>
        simp only [Bool.false_eq_true, Bool.false_and, ite_false]
        exact (sumFin_zero N).symm
      | true =>
        simp only [ite_true, Bool.true_and]
    rw [hL, sumFin_comm]
    apply sumFin_congr
    intro v hv
    cases hRv : R v with
    | false =>
      have h0 : sumFin N (fun u => if (R u && false && G.adj u v && G.adj s1 v) = true then 1 else 0) =
          sumFin N (fun _ => 0) := sumFin_congr (fun u _ => by simp)
      rw [h0, sumFin_zero]; simp
    | true =>
      cases hs1v : G.adj s1 v with
      | false =>
        have h0 : sumFin N (fun u => if (R u && true && G.adj u v && false) = true then 1 else 0) =
            sumFin N (fun _ => 0) := sumFin_congr (fun u _ => by simp)
        rw [h0, sumFin_zero]; simp
      | true =>
        simp only [ite_true]
        unfold degIn
        apply sumFin_congr
        intro u hu
        rw [G.symm u v hu hv]
        cases R u <;> cases G.adj v u <;> rfl
  have hf3_eq : sumFin N f3 = 2 * cardB N R +
      sumFin N (fun u => if R u then (if G.adj s1 u then degIn G R u else 0) else 0) := by
    dsimp only [f3]
    have hsplit : sumFin N (fun u => if R u then 2 + (if G.adj s1 u then degIn G R u else 0) else 0) =
        sumFin N (fun u => (2 * (if R u then 1 else 0)) +
          (if R u then (if G.adj s1 u then degIn G R u else 0) else 0)) := by
      apply sumFin_congr
      intro u _
      cases R u <;> cases G.adj s1 u <;> rfl
    rw [hsplit, sumFin_add, sumFin_mul_left]
    rfl
  rw [hf1_eq, hf2_eq, hf3_eq] at hsum_le
  omega

/-- Helper subsets for splitting `U` into the `s2`-star `starS = {s2} U starL` and remainder `remR`. -/
def starL {N : Nat} (G : CubicGraph N) (U : Nat → Bool) (s2 : Nat) : Nat → Bool :=
  fun u => if u = s2 then false else U u && G.adj s2 u

def starS {N : Nat} (G : CubicGraph N) (U : Nat → Bool) (s2 : Nat) : Nat → Bool :=
  insertV (starL G U s2) s2

def remR {N : Nat} (G : CubicGraph N) (U : Nat → Bool) (s2 : Nat) : Nat → Bool :=
  fun u => U u && !(starS G U s2 u)

/-- Core Girth-5 Unburned-Forest Lemma: if `G[U]` has degree `<= 1` at every vertex other than `s2`,
    and `s1` is outside `U`, then girth `>= 5` (`no_c3` on `K_2` components and `no_c3` + `no_c4`
    on the `s2`-star) forces `2 * |E(U)| + 2 * deg_U(s1) <= 2 * |U|`. -/
theorem girth5_unburned_forest_bound {N : Nat} (G : CubicGraph N) (hg : GirthGe5 G)
    (U : Nat → Bool) {s1 s2 : Nat} (hs1 : s1 < N) (hs2 : s2 < N)
    (hUs1 : U s1 = false)
    (hdeg1 : ∀ u, u < N → U u = true → u ≠ s2 → degIn G U u ≤ 1) :
    twoEdgesIn G U + 2 * degIn G U s1 ≤ 2 * cardB N U := by
  cases hUs2 : U s2 with
  | false =>
    refine maxdeg1_no_c3_bound G hg U hs1 ?_
    intro u hu hUu
    have hne : u ≠ s2 := by
      intro heq; subst heq; rw [hUs2] at hUu; cases hUu
    exact hdeg1 u hu hUu hne
  | true =>
    have hLs2 : starL G U s2 s2 = false := by simp [starL]
    have hS_sub : ∀ u, starS G U s2 u = true → U u = true := by
      intro u hSu
      unfold starS insertV starL at hSu
      by_cases hus2 : u = s2
      · subst hus2; exact hUs2
      · simp [hus2] at hSu; exact hSu.1
    have hcard_split : cardB N U = cardB N (remR G U s2) + cardB N (starS G U s2) := by
      unfold cardB remR
      rw [← sumFin_add]
      apply sumFin_congr
      intro u _
      cases hSu : starS G U s2 u with
      | false => simp
      | true => simp [hS_sub u hSu]
    have hdeg_s1_split : degIn G U s1 = degIn G (remR G U s2) s1 + degIn G (starS G U s2) s1 := by
      unfold degIn remR
      rw [← sumFin_add]
      apply sumFin_congr
      intro v _
      cases hSv : starS G U s2 v with
      | false => simp
      | true => simp [hS_sub v hSv]
    have htwo_split : twoEdgesIn G U =
        sumFin N (fun u => if remR G U s2 u then degIn G U u else 0) +
        sumFin N (fun u => if starS G U s2 u then degIn G U u else 0) := by
      unfold twoEdgesIn remR
      rw [← sumFin_add]
      apply sumFin_congr
      intro u _
      cases hSu : starS G U s2 u with
      | false => simp
      | true => simp [hS_sub u hSu]
    have hno_cross : ∀ u v, u < N → v < N → remR G U s2 u = true → starS G U s2 v = true →
        G.adj u v = false := by
      intro u v hu hv hRu hSv
      cases huv : G.adj u v with
      | false => rfl
      | true =>
        unfold remR at hRu
        have hUu : U u = true := by cases h1 : U u <;> simp_all
        have hSu : starS G U s2 u = false := by cases h2 : starS G U s2 u <;> simp_all
        have hus2 : u ≠ s2 := by
          intro heq; subst heq
          have hss : starS G U u u = true := by simp [starS, insertV]
          rw [hss] at hSu; cases hSu
        have hns2u : G.adj s2 u = false := by
          unfold starS insertV starL at hSu
          simp [hus2, hUu] at hSu
          exact hSu
        by_cases hvs2 : v = s2
        · subst hvs2
          rw [G.symm u v hu hv, hns2u] at huv
          cases huv
        · have hLv : starL G U s2 v = true := by
            unfold starS insertV at hSv
            simp [hvs2] at hSv
            exact hSv
          unfold starL at hLv
          simp [hvs2] at hLv
          rcases hLv with ⟨hUv, hs2v⟩
          have hdv1 : degIn G U v ≤ 1 := hdeg1 v hv hUv hvs2
          have hPu : (U u && G.adj v u) = true := by
            rw [G.symm v u hv hu]; simp [hUu, huv]
          have hPs2 : (U s2 && G.adj v s2) = true := by
            rw [G.symm v s2 hv hs2]; simp [hUs2, hs2v]
          have hdv2 : 2 ≤ degIn G U v := by
            unfold degIn
            by_cases hlt : u < s2
            · exact sumFin_bool_ge_two_of_pair (P := fun w => U w && G.adj v w) hlt hs2 hPu hPs2
            · have hgt : s2 < u := by omega
              exact sumFin_bool_ge_two_of_pair (P := fun w => U w && G.adj v w) hgt hu hPs2 hPu
          omega
    have hdeg_R_eq : ∀ u, u < N → remR G U s2 u = true → degIn G U u = degIn G (remR G U s2) u := by
      intro u hu hRu
      unfold degIn remR
      apply sumFin_congr
      intro v hv
      cases hSv : starS G U s2 v with
      | false => simp
      | true =>
        have hno := hno_cross u v hu hv hRu hSv
        simp [hno]
    have hsumR_eq : sumFin N (fun u => if remR G U s2 u then degIn G U u else 0) =
        twoEdgesIn G (remR G U s2) := by
      unfold twoEdgesIn
      apply sumFin_congr
      intro u hu
      cases hRu : remR G U s2 u with
      | false => rfl
      | true => simp [hdeg_R_eq u hu hRu]
    have hR_bound : twoEdgesIn G (remR G U s2) + 2 * degIn G (remR G U s2) s1 ≤
        2 * cardB N (remR G U s2) := by
      refine maxdeg1_no_c3_bound G hg (remR G U s2) hs1 ?_
      intro u hu hRu
      rw [← hdeg_R_eq u hu hRu]
      have hUu : U u = true := by unfold remR at hRu; cases h : U u <;> simp_all
      have hus2 : u ≠ s2 := by
        intro heq; subst heq
        have hSs2 : starS G U u u = true := by simp [starS, insertV]
        unfold remR at hRu; simp [hSs2] at hRu
      exact hdeg1 u hu hUu hus2
    have hcardS : cardB N (starS G U s2) = cardB N (starL G U s2) + 1 :=
      cardB_insert hs2 (starL G U s2) hLs2
    have hdegS_s1 : degIn G (starS G U s2) s1 =
        degIn G (starL G U s2) s1 + (if G.adj s1 s2 then 1 else 0) :=
      degIn_insert_of_ne G (starL G U s2) hs2 hLs2 hs1
    have hdegU_s2 : degIn G U s2 = cardB N (starL G U s2) := by
      unfold degIn cardB starL
      apply sumFin_congr
      intro v hv
      by_cases hvs2 : v = s2
      · subst hvs2; simp [G.irrefl v hv]
      · simp [hvs2]
    have hsumS_eq : sumFin N (fun u => if starS G U s2 u then degIn G U u else 0) =
        sumFin N (fun u => if starL G U s2 u then degIn G U u else 0) + degIn G U s2 := by
      unfold starS insertV
      have hpt := sumFin_point_update hs2
        (fun u => if starL G U s2 u then degIn G U u else 0) (degIn G U s2)
      have hcong : sumFin N (fun u => if (if u = s2 then true else starL G U s2 u) = true
                                      then degIn G U u else 0) =
          sumFin N (fun u => if u = s2 then degIn G U s2
                             else if starL G U s2 u then degIn G U u else 0) := by
        apply sumFin_congr
        intro u _
        by_cases hus2 : u = s2
        · subst hus2; simp
        · simp [hus2]
      rw [hcong]
      simp only [hLs2, Bool.false_eq_true, ite_false, Nat.add_zero] at hpt
      exact hpt
    have hsumL_le : sumFin N (fun u => if starL G U s2 u then degIn G U u else 0) ≤
        cardB N (starL G U s2) := by
      unfold cardB
      apply sumFin_le
      intro u hu
      cases hLu : starL G U s2 u with
      | false => exact Nat.le_refl 0
      | true =>
        unfold starL at hLu
        by_cases hus2 : u = s2
        · simp [hus2] at hLu
        · simp [hus2] at hLu
          exact hdeg1 u hu hLu.1 hus2
    have hstar_s1 : degIn G (starL G U s2) s1 + (if G.adj s1 s2 then 1 else 0) ≤ 1 := by
      cases hs12_adj : G.adj s1 s2 with
      | true =>
        simp only [ite_true]
        have h0 : degIn G (starL G U s2) s1 = 0 := by
          unfold degIn
          have hcong : sumFin N (fun v => if starL G U s2 v && G.adj s1 v then 1 else 0) =
              sumFin N (fun _ => 0) := by
            apply sumFin_congr
            intro v hv
            cases hLv : starL G U s2 v with
            | false => simp
            | true =>
              unfold starL at hLv
              by_cases hvs2 : v = s2
              · simp [hvs2] at hLv
              · simp [hvs2] at hLv
                have hnot := hg.no_triangle hs1 hs2 hv hs12_adj hLv.2
                simp [hnot]
          rw [hcong, sumFin_zero]
        omega
      | false =>
        simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        cases Nat.lt_or_ge (degIn G (starL G U s2) s1) 2 with
        | inl hlt => omega
        | inr hge2 =>
          unfold degIn at hge2
          rcases sumFin_bool_ge_two_exists_pair hge2 with ⟨l1, l2, hl12, hl2N, hp1, hp2⟩
          have hl1N : l1 < N := Nat.lt_trans hl12 hl2N
          have hLl1 : starL G U s2 l1 = true := by cases h : starL G U s2 l1 <;> simp_all
          have hs1l1 : G.adj s1 l1 = true := by cases h : G.adj s1 l1 <;> simp_all
          have hLl2 : starL G U s2 l2 = true := by cases h : starL G U s2 l2 <;> simp_all
          have hs1l2 : G.adj s1 l2 = true := by cases h : G.adj s1 l2 <;> simp_all
          have hs2l1 : G.adj s2 l1 = true := by
            unfold starL at hLl1
            by_cases h1 : l1 = s2 <;> simp_all
          have hs2l2 : G.adj s2 l2 = true := by
            unfold starL at hLl2
            by_cases h2 : l2 = s2 <;> simp_all
          have hs1_ne_s2 : s1 ≠ s2 := by
            intro heq; subst heq; rw [hUs1] at hUs2; cases hUs2
          have hl1_ne_l2 : l1 ≠ l2 := Nat.ne_of_lt hl12
          have hl1s2 : G.adj l1 s2 = true := by rw [G.symm l1 s2 hl1N hs2]; exact hs2l1
          have hl2s1 : G.adj l2 s1 = true := by rw [G.symm l2 s1 hl2N hs1]; exact hs1l2
          have hno4 := hg.no_quad hs1 hl1N hs2 hl2N hs1_ne_s2 hl1_ne_l2 hs1l1 hl1s2 hs2l2
          rw [hno4] at hl2s1
          cases hl2s1
    omega

/-- Two-Round Final Drop Theorem for Girth >= 5 Cubic Graphs:
    If `B1 = burnRound G B s1` is not yet all-burned, and `burnRound G B1 s2` burns all of `G`,
    then `N + 2 <= potential G B`. -/
theorem two_round_final_drop_girth5 {N : Nat} (G : CubicGraph N) (hg : GirthGe5 G)
    (B : Nat → Bool) {s1 s2 : Nat} (hs1 : s1 < N) (hs2 : s2 < N)
    (hnot1 : ∃ w, w < N ∧ burnRound G B s1 w = false)
    (hfin2 : ∀ u, u < N → burnRound G (burnRound G B s1) s2 u = true) :
    N + 2 ≤ potential G B := by
  have hple : potential G (passiveStep G B) ≤ potential G B := passive_step_le G B
  cases hP1s1 : passiveStep G B s1 with
  | true =>
    have hB1_eq : ∀ u, u < N → burnRound G B s1 u = passiveStep G B u := by
      intro u _
      unfold burnRound insertV
      by_cases hus1 : u = s1
      · subst hus1; simp [hP1s1]
      · simp [hus1]
    have hdrop := final_round_drop G (burnRound G B s1) hs2 hnot1 hfin2
    rw [potential_congr G hB1_eq] at hdrop
    omega
  | false =>
    have hUs1 : (!(burnRound G B s1 s1)) = false := by
      simp [burnRound, insertV]
    have hW_eq : ∀ u, u < N → (fun x => !(passiveStep G B x)) u =
        insertV (fun v => !(burnRound G B s1 v)) s1 u := by
      intro u _
      dsimp only
      unfold burnRound insertV
      by_cases hus1 : u = s1
      · subst hus1; simp [hP1s1]
      · simp [hus1]
    have hcardW : cardB N (fun u => !(passiveStep G B u)) =
        cardB N (fun v => !(burnRound G B s1 v)) + 1 := by
      rw [cardB_congr hW_eq, cardB_insert hs1 (fun v => !(burnRound G B s1 v)) hUs1]
    have htwoW : twoEdgesIn G (fun u => !(passiveStep G B u)) =
        twoEdgesIn G (fun v => !(burnRound G B s1 v)) +
        2 * degIn G (fun v => !(burnRound G B s1 v)) s1 := by
      rw [twoEdgesIn_congr G hW_eq, twoEdgesIn_insert G (fun v => !(burnRound G B s1 v)) hs1 hUs1]
    have hdeg1 : ∀ u, u < N → (!(burnRound G B s1 u)) = true → u ≠ s2 →
        degIn G (fun v => !(burnRound G B s1 v)) u ≤ 1 := by
      intro u hu hUu hus2
      have hB1u : burnRound G B s1 u = false := by
        cases h : burnRound G B s1 u <;> simp_all
      have hf : insertV (passiveStep G (burnRound G B s1)) s2 u = true := hfin2 u hu
      unfold insertV at hf
      simp [hus2] at hf
      unfold passiveStep at hf
      rw [hB1u, Bool.false_or] at hf
      have hdeg2 : 2 ≤ degIn G (burnRound G B s1) u := ge2_eq_true.mp hf
      have hsum3 : degIn G (burnRound G B s1) u + degIn G (fun v => !(burnRound G B s1 v)) u = 3 :=
        degIn_add_compl G (burnRound G B s1) hu
      omega
    have hforest := girth5_unburned_forest_bound G hg (fun v => !(burnRound G B s1 v))
      hs1 hs2 hUs1 hdeg1
    have hcomp := potential_complement_eq G (passiveStep G B)
    omega

/-- Run a sequence of seeds starting from burned set `B`. -/
def runBurning {N : Nat} (G : CubicGraph N) (B : Nat → Bool) : List Nat → (Nat → Bool)
  | [] => B
  | s :: rest => runBurning G (burnRound G B s) rest

theorem exists_false_of_not_all {k : Nat} (f : Nat → Bool)
    (h : ¬ ∀ u, u < k → f u = true) : ∃ w, w < k ∧ f w = false := by
  induction k with
  | zero => exfalso; apply h; intro u hu; omega
  | succ m ih =>
    cases hfm : f m with
    | false => exact ⟨m, Nat.lt_succ_self m, hfm⟩
    | true =>
      have hm : ¬ ∀ u, u < m → f u = true := by
        intro hall; apply h; intro u hu
        by_cases hum : u = m
        · subst hum; exact hfm
        · exact hall u (by omega)
      rcases ih hm with ⟨w, hwm, hfw⟩
      exact ⟨w, Nat.lt_succ_of_lt hwm, hfw⟩

/-- Universal Cubic Lower Bound (`N + 6 <= 4 * T`) for ALL cubic graphs of any girth. -/
theorem cubic_b2_universal_lower_bound {N : Nat} (G : CubicGraph N) (hN : 1 ≤ N)
    (seeds : List Nat) (hvalid : ∀ s, s ∈ seeds → s < N)
    (hburns : ∀ u, u < N → runBurning G (fun _ => false) seeds u = true) :
    N + 6 ≤ 4 * seeds.length := by
  have hgen : ∀ (L : List Nat) (B : Nat → Bool),
      (∀ s, s ∈ L → s < N) →
      (∃ w, w < N ∧ B w = false) →
      (∀ u, u < N → runBurning G B L u = true) →
      1 ≤ L.length ∧ N + 6 ≤ potential G B + 4 * L.length := by
    intro L
    induction L with
    | nil =>
      intro B _ ⟨w, hw, hBw⟩ hfin
      have h1 := hfin w hw
      simp [runBurning, hBw] at h1
    | cons s rest ih =>
      intro B hval hnot hfin
      have hs : s < N := hval s (by simp)
      by_cases hall1 : ∀ u, u < N → burnRound G B s u = true
      · have hdrop := final_round_drop G B hs hnot hall1
        simp only [List.length_cons]
        omega
      · have hnot1 := exists_false_of_not_all (burnRound G B s) hall1
        have hrest : ∀ x, x ∈ rest → x < N := fun x hx => hval x (by simp [hx])
        have ⟨hlen, hbound⟩ := ih (burnRound G B s) hrest hnot1 hfin
        have hstep := burnRound_le G B hs
        simp only [List.length_cons]
        omega
  have hnot0 : ∃ w, w < N ∧ (fun _ => false) w = false := ⟨0, hN, rfl⟩
  have ⟨_, hbound⟩ := hgen seeds (fun _ => false) hvalid hnot0 hburns
  rw [potential_empty G] at hbound
  omega

/-- **Main Girth >= 5 Theorem (`4 * T >= N + 10`)**:
    Every finite simple 3-regular graph `G` (`1 <= N`) of girth `>= 5` requires
    `N + 10 <= 4 * seeds.length` (i.e. `b_2(G) >= floor(N / 4) + 3`). -/
theorem cubic_girth5_b2_four_T_ge_N_plus_ten {N : Nat} (G : CubicGraph N) (hg : GirthGe5 G)
    (hN : 1 ≤ N) (seeds : List Nat) (hvalid : ∀ s, s ∈ seeds → s < N)
    (hburns : ∀ u, u < N → runBurning G (fun _ => false) seeds u = true) :
    N + 10 ≤ 4 * seeds.length := by
  have hgen : ∀ (L : List Nat) (B : Nat → Bool),
      (∀ s, s ∈ L → s < N) →
      (∃ w, w < N ∧ B w = false) →
      (∀ u, u < N → runBurning G B L u = true) →
      (L.length = 1 ∧ N + 2 ≤ potential G B) ∨
      (2 ≤ L.length ∧ N + 10 ≤ potential G B + 4 * L.length) := by
    intro L
    induction L with
    | nil =>
      intro B _ ⟨w, hw, hBw⟩ hfin
      have h1 := hfin w hw
      simp [runBurning, hBw] at h1
    | cons s1 tail ih =>
      intro B hval hnot hfin
      have hs1 : s1 < N := hval s1 (by simp)
      cases tail with
      | nil =>
        left
        have hdrop := final_round_drop G B hs1 hnot hfin
        exact ⟨rfl, hdrop⟩
      | cons s2 rest =>
        by_cases hall1 : ∀ u, u < N → burnRound G B s1 u = true
        · right
          have hdrop := final_round_drop G B hs1 hnot hall1
          simp only [List.length_cons]
          omega
        · have hnot1 := exists_false_of_not_all (burnRound G B s1) hall1
          have htail : ∀ x, x ∈ (s2 :: rest) → x < N := fun x hx => hval x (by simp [hx])
          have hs2 : s2 < N := htail s2 (by simp)
          rcases ih (burnRound G B s1) htail hnot1 hfin with ⟨hlen1, _⟩ | ⟨hlen2, hbound2⟩
          · right
            have hrest_nil : rest = [] := by
              cases rest with
              | nil => rfl
              | cons _ _ => simp at hlen1
            subst hrest_nil
            have hdrop2 := two_round_final_drop_girth5 G hg B hs1 hs2 hnot1 hfin
            simp only [List.length_cons, List.length_nil]
            omega
          · right
            have hstep := burnRound_le G B hs1
            simp only [List.length_cons] at hlen2 hbound2 ⊢
            omega
  have hnot0 : ∃ w, w < N ∧ (fun _ => false) w = false := ⟨0, hN, rfl⟩
  rcases hgen seeds (fun _ => false) hvalid hnot0 hburns with ⟨_, hbad⟩ | ⟨_, hgood⟩
  · rw [potential_empty G] at hbad; omega
  · rw [potential_empty G] at hgood; omega

/-- Direct affirmative proof of the `4 * T >= N + 8` conjecture for girth `>= 5` cubic graphs. -/
theorem cubic_girth5_b2_four_T_ge_N_plus_eight {N : Nat} (G : CubicGraph N) (hg : GirthGe5 G)
    (hN : 1 ≤ N) (seeds : List Nat) (hvalid : ∀ s, s ∈ seeds → s < N)
    (hburns : ∀ u, u < N → runBurning G (fun _ => false) seeds u = true) :
    N + 8 ≤ 4 * seeds.length := by
  have h10 := cubic_girth5_b2_four_T_ge_N_plus_ten G hg hN seeds hvalid hburns
  omega

/-- Floor-form lower bound `N / 4 + 3 <= seeds.length` for girth `>= 5` cubic graphs. -/
theorem cubic_girth5_b2_floor_plus_three {N : Nat} (G : CubicGraph N) (hg : GirthGe5 G)
    (hN : 1 ≤ N) (seeds : List Nat) (hvalid : ∀ s, s ∈ seeds → s < N)
    (hburns : ∀ u, u < N → runBurning G (fun _ => false) seeds u = true) :
    N / 4 + 3 ≤ seeds.length := by
  have h10 := cubic_girth5_b2_four_T_ge_N_plus_ten G hg hN seeds hvalid hburns
  omega

/-- Generalized Petersen `GP(n, k)` (`N = 2 * n`) girth `>= 5` lower bound `n / 2 + 3 <= T`. -/
theorem gp_girth5_b2_lower_bound {n : Nat} (G : CubicGraph (2 * n)) (hg : GirthGe5 G)
    (hn : 1 ≤ n) (seeds : List Nat) (hvalid : ∀ s, s ∈ seeds → s < 2 * n)
    (hburns : ∀ u, u < 2 * n → runBurning G (fun _ => false) seeds u = true) :
    2 * n + 10 ≤ 4 * seeds.length ∧ n / 2 + 3 ≤ seeds.length := by
  have h10 := cubic_girth5_b2_four_T_ge_N_plus_ten G hg (by omega) seeds hvalid hburns
  omega

end CubicGirth5B2LowerBound

#print axioms CubicGirth5B2LowerBound.cubic_b2_universal_lower_bound
#print axioms CubicGirth5B2LowerBound.two_round_final_drop_girth5
#print axioms CubicGirth5B2LowerBound.cubic_girth5_b2_four_T_ge_N_plus_ten
#print axioms CubicGirth5B2LowerBound.cubic_girth5_b2_four_T_ge_N_plus_eight
#print axioms CubicGirth5B2LowerBound.cubic_girth5_b2_floor_plus_three
#print axioms CubicGirth5B2LowerBound.gp_girth5_b2_lower_bound
