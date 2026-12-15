/-
  AlpLab Formalization: GenClosedHelmRBurningAndFinBridge20261215.lean
  Task ID   : DVR-5F16122ACA95 / IS-CH-FINRANGE-BRIDGE-LEAN-20261223
  Package   : KOMUTAN-DALGA-20261215-10-fsporkulubu9 (KOL 5)
  Topic     : KONU-4-ONCU-ARGE-VITRIN
  Author    : Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
  Date      : 2026-12-15
  Toolchain : Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true, zero Mathlib,
              zero import, zero sorry, zero axiom, zero native_decide, zero decide)

  HONEST FORMALIZATION SCOPE (WHAT IS PROVED vs. WHAT IS NOT CLAIMED HERE):
  1. PROVED UNCONDITIONALLY FOR ALL PARAMETERS (UNIVERSAL QUANTIFICATION, ZERO FINITE DECIDE):
     (A) General `countFinAux` Infrastructure and `SimpleGraph N` Degree Bridge (`DVR-5F16122ACA95`):
         - Universal `r`-burning operators on `SimpleGraph N`: `vertexDeg`, `blueNeighbors`,
           `propStepR`, `srcPred`, `roundStepR`, `runRoundsAuxR`, `runRoundsR`, `AllBlue`,
           and `BurnsInR`, with exact `r = 2` specialization matching `ClosedHelm2BurningAllK20261215.lean`.
         - `countFinAux_mono` & `countFinAux_mono_le`: universal monotonicity
           `(∀ u, P u = true -> Q u = true) -> countFinAux N P i <= countFinAux N Q i`
           by induction for all `i` (and explicitly for all `i <= N`).
         - `blueNeighbors_le_vertexDeg`: `blueNeighbors G B v <= vertexDeg G v` for all `N, G, B, v`.
         - `countFinAux_diff_false`: if `B w = false` and `G.adj v w = true`, then
           `blueNeighbors G B v + 1 <= vertexDeg G v` (and `countFinAux_two_diff_false` for two
           distinct unburned neighbors).
     (B) Universal Immune-Vertex (`vertexDeg G v < r`) Lower Bound Theorem:
         - `immune_no_contagion`: `vertexDeg G v < r -> propStepR r G B v = B v`.
         - `immune_must_be_seeded`: `vertexDeg G v < r -> runRoundsR r G seq v = true -> ∃ src, src ∈ seq ∧ srcPred src v = true`.
         - Cardinality bridge via `countSeeds P seq`:
           `immune_burned_le_countSeeds`, `immune_burned_le_seq_length`
           (`countFinAux N (fun v => decide (vertexDeg G v < r) && runRoundsR r G seq v) N <= seq.length`),
           and `immune_lower_bound_of_burnsInR`
           (`BurnsInR G r k -> countFinAux N (fun v => decide (vertexDeg G v < r)) N <= k`).
     (C) Universal Degree-`<= r` Mutual-Deadlock Pair Theorem, Disjoint-Pairs Lower Bound &
         Degree-`<= r` Cycle Arc-Locking (`ceil(n / 2)`) Theorem:
         - `mutual_deadlock_pair_forever_white` (and `mutual_deadlock_pair_forever_white_aux`,
           `adj_deg_le_r_not_both_unseeded`): for any mutually adjacent pair `{u, v}` with
           `vertexDeg G u <= r` and `vertexDeg G v <= r`, starting from `B u = false ∧ B v = false`,
           neither vertex can reach `r` blue neighbors without the other burning first; hence
           BOTH `u` and `v` remain `false` (white) forever unless at least one of `{u, v}` is
           directly chosen as a seed.
         - `unseeded_deg_le_r_core_forever_white`: any subset `S` whose members all have
           `vertexDeg G v <= r` and at least one neighbor in `S` stays completely white forever
           whenever `countSeeds S seq = 0`.
         - `disjoint_deadlock_pairs_seed_lower_bound`: for any list `pairs` of pairwise vertex-disjoint
           degree-`<= r` adjacent pairs, `pairs.length <= countSeeds P seq <= seq.length` whenever
           every pair has at least one burned endpoint (`BurnsInR G r k -> pairs.length <= k`).
         - `cycle_unseeded_arc_ge2_forever_white` & `cycle_deg_le_r_ceil_half_seeds_lower_bound`:
           on any `n`-cycle (`n >= 2`) of distinct vertices of degree `<= r`, every unseeded arc
           of length `>= 2` stays white forever and every burn of the cycle places at least
           `(n + 1) / 2` (`ceil(n / 2)`) direct seeds on the cycle.
     (D) Generalized Concentric Closed Helm `genClosedHelmGraph m n` (`CH_{m, n}`) and Exact
         `CH_n` `countFinAux` Neighborhood & Degree Bridge (`IS-CH-FINRANGE-BRIDGE-LEAN-20261223`):
         - `genClosedHelmGraph m n` on `Fin (m * n + 1)`, symmetry/looplessness, and exact `m = 2`
           pointwise equality `genClosedHelmGraph_two_adj_eq` with `closedHelmGraph n` (`1 <= n`).
         - Exact `CH_n` `countFinAux` bridges (`closedHelm_hub_blueNeighbors_eq`,
           `closedHelm_hub_deg_eq_n`, `closedHelm_inner_blueNeighbors_eq`,
           `closedHelm_inner_deg_eq_four`, `closedHelm_outer_blueNeighbors_eq`,
           `closedHelm_outer_deg_eq_three`) and 1-step `roundStepR` sector evolution equations.
         - Exact outer-layer `L_m` degree `= 3` (`genClosedHelm_outer_deg_eq_three`) and `r = 3` /
           `r >= 4` lower bounds on `genClosedHelmGraph m n` for all `m >= 2` and `n >= 3`:
           zero outer seeds keeps `L_m` all-white, unseeded outer arcs of length `>= 2` stay white,
           `BurnsInR (genClosedHelmGraph m n) 3 k -> (n + 1) / 2 <= k`, and
           `4 <= r -> BurnsInR (genClosedHelmGraph m n) r k -> n <= k`.

  2. HONEST BOUNDARY (WHAT IS NOT CLAIMED IN THIS FILE):
     - Multi-round `r = 2` wave-propagation upper-bound witnesses on `genClosedHelmGraph m n` for
       `m >= 3` and the small-`k` (`k <= 8`) finite case-split certificates for `CH_n` at `r = 2`
       (proved separately in `ClosedHelm2BurningAllK20261215.lean` and dual SAT/ILP verifiers)
       are not claimed here.
-/
-- SCOPE_END

namespace AlpLab.GenClosedHelmRBurning

/-! ### Section 0: Constructive `Nat` / `Fin` / `Bool` Helpers -/

theorem nat_beq_refl : ∀ a : Nat, (a == a) = true
  | 0 => rfl
  | a + 1 => nat_beq_refl a

theorem nat_beq_of_eq {a b : Nat} (h : a = b) : (a == b) = true :=
  h ▸ nat_beq_refl a

theorem nat_eq_of_beq : ∀ {a b : Nat}, (a == b) = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_eq_of_beq h)

theorem nat_beq_eq_false_of_ne : ∀ {a b : Nat}, a ≠ b -> (a == b) = false
  | 0, 0, h => False.elim (h rfl)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => @nat_beq_eq_false_of_ne a b (fun hab => h (congrArg Nat.succ hab))

theorem nat_ne_of_beq_eq_false {a b : Nat} (h : (a == b) = false) : a ≠ b := by
  intro hab
  rw [hab, nat_beq_refl] at h
  exact Bool.noConfusion h

theorem nat_beq_congr {a b c d : Nat} (h1 : a = b -> c = d) (h2 : c = d -> a = b) :
    (a == b) = (c == d) := by
  cases hab : (a == b) with
  | true => exact (nat_beq_of_eq (h1 (nat_eq_of_beq hab))).symm
  | false =>
    have hne : a ≠ b := nat_ne_of_beq_eq_false hab
    exact (nat_beq_eq_false_of_ne (fun hcd => hne (h2 hcd))).symm

theorem fin_eq_of_val_beq {N : Nat} {u v : Fin N} (h : (u.1 == v.1) = true) : u = v :=
  Fin.ext (nat_eq_of_beq h)

theorem bool_if_le_of_imp {p q : Bool} (h : p = true -> q = true) :
    (if p then 1 else 0) <= (if q then 1 else 0) := by
  cases hp : p with
  | false => exact Nat.zero_le _
  | true =>
    rw [h hp]
    exact Nat.le_refl 1

theorem bool_if_or_disjoint {p q : Bool} (hdisj : p = true -> q = true -> False) :
    (if (p || q) then 1 else 0) = (if p then 1 else 0) + (if q then 1 else 0) := by
  cases hp : p with
  | false =>
    cases hq : q <;> rfl
  | true =>
    cases hq : q with
    | false => rfl
    | true => exact False.elim (hdisj hp hq)

theorem bool_or_and_distrib_right (p q b : Bool) :
    ((p || q) && b) = ((p && b) || (q && b)) := by
  cases p <;> cases q <;> cases b <;> rfl

theorem le_one_of_le_two {m : Nat} (hm : 2 <= m) : 1 <= m :=
  Nat.le_of_succ_le hm

theorem le_one_of_le_three {n : Nat} (hn : 3 <= n) : 1 <= n :=
  Nat.le_of_succ_le (Nat.le_of_succ_le hn)

theorem le_two_of_le_three {n : Nat} (hn : 3 <= n) : 2 <= n :=
  Nat.le_of_succ_le hn

/-! ### Section 1 (Part A): `SimpleGraph N`, General `r`-Burning & `countFinAux` Degree Bridge -/

structure SimpleGraph (N : Nat) where
  adj : Fin N -> Fin N -> Bool

def countFinAux (N : Nat) (P : Fin N -> Bool) : Nat -> Nat
  | 0 => 0
  | i + 1 =>
    countFinAux N P i + (if h : i < N then (if P ⟨i, h⟩ then 1 else 0) else 0)

theorem countFinAux_succ (N : Nat) (P : Fin N -> Bool) (i : Nat) :
    countFinAux N P (i + 1) =
    countFinAux N P i + (if h : i < N then (if P ⟨i, h⟩ then 1 else 0) else 0) := rfl

def vertexDeg {N : Nat} (G : SimpleGraph N) (v : Fin N) : Nat :=
  countFinAux N (G.adj v) N

def blueNeighbors {N : Nat} (G : SimpleGraph N) (B : Fin N -> Bool) (v : Fin N) : Nat :=
  countFinAux N (fun u => G.adj v u && B u) N

def propStepR (r : Nat) {N : Nat} (G : SimpleGraph N) (B : Fin N -> Bool) (v : Fin N) : Bool :=
  B v || decide (r <= blueNeighbors G B v)

def srcPred {N : Nat} (src : Option (Fin N)) (v : Fin N) : Bool :=
  match src with
  | none => false
  | some s => s.1 == v.1

def roundStepR (r : Nat) {N : Nat} (G : SimpleGraph N) (B : Fin N -> Bool)
    (src : Option (Fin N)) (v : Fin N) : Bool :=
  propStepR r G B v || srcPred src v

def runRoundsAuxR (r : Nat) {N : Nat} (G : SimpleGraph N) (B : Fin N -> Bool) :
    List (Option (Fin N)) -> (Fin N -> Bool)
  | [] => B
  | src :: rest => runRoundsAuxR r G (roundStepR r G B src) rest

def runRoundsR (r : Nat) {N : Nat} (G : SimpleGraph N)
    (seq : List (Option (Fin N))) : Fin N -> Bool :=
  runRoundsAuxR r G (fun _ => false) seq

def AllBlue (N : Nat) (B : Fin N -> Bool) : Prop :=
  ∀ v : Fin N, B v = true

def BurnsInR {N : Nat} (G : SimpleGraph N) (r k : Nat) : Prop :=
  ∃ seq : List (Option (Fin N)), seq.length = k ∧ AllBlue N (runRoundsR r G seq)

theorem countFinAux_congr_lt {N : Nat} (P Q : Fin N -> Bool) :
    ∀ (i : Nat), (∀ u : Fin N, u.1 < i -> P u = Q u) ->
      countFinAux N P i = countFinAux N Q i
  | 0, _ => rfl
  | i + 1, hPQ => by
    unfold countFinAux
    rw [countFinAux_congr_lt P Q i (fun u hu => hPQ u (Nat.lt_succ_of_lt hu))]
    cases Nat.decLt i N with
    | isFalse hnot =>
      simp only [hnot, ↓reduceDIte]
    | isTrue hlt =>
      simp only [hlt, ↓reduceDIte]
      rw [hPQ ⟨i, hlt⟩ (Nat.lt_succ_self i)]

theorem countFinAux_congr {N : Nat} (P Q : Fin N -> Bool)
    (hPQ : ∀ u : Fin N, P u = Q u) (i : Nat) :
    countFinAux N P i = countFinAux N Q i :=
  countFinAux_congr_lt P Q i (fun u _ => hPQ u)

theorem countFinAux_all_false {N : Nat} (P : Fin N -> Bool)
    (hP : ∀ u : Fin N, P u = false) :
    ∀ i : Nat, countFinAux N P i = 0
  | 0 => rfl
  | i + 1 => by
    unfold countFinAux
    rw [countFinAux_all_false P hP i]
    cases Nat.decLt i N with
    | isFalse hnot =>
      simp only [hnot, ↓reduceDIte]
    | isTrue hlt =>
      simp only [hlt, ↓reduceDIte]
      rw [hP ⟨i, hlt⟩]
      rfl

theorem countFinAux_mono_lt {N : Nat} (P Q : Fin N -> Bool) :
    ∀ (i : Nat), (∀ u : Fin N, u.1 < i -> P u = true -> Q u = true) ->
      countFinAux N P i <= countFinAux N Q i
  | 0, _ => Nat.le_refl 0
  | i + 1, hPQ => by
    unfold countFinAux
    have ih := countFinAux_mono_lt P Q i (fun u hu => hPQ u (Nat.lt_succ_of_lt hu))
    have hterm :
        (if h : i < N then (if P ⟨i, h⟩ then 1 else 0) else 0) <=
        (if h : i < N then (if Q ⟨i, h⟩ then 1 else 0) else 0) := by
      cases Nat.decLt i N with
      | isFalse hnot =>
        simp only [hnot, ↓reduceDIte]
        exact Nat.le_refl 0
      | isTrue hlt =>
        simp only [hlt, ↓reduceDIte]
        exact bool_if_le_of_imp (hPQ ⟨i, hlt⟩ (Nat.lt_succ_self i))
    exact Nat.add_le_add ih hterm

theorem countFinAux_mono {N : Nat} (P Q : Fin N -> Bool)
    (hPQ : ∀ u : Fin N, P u = true -> Q u = true) (i : Nat) :
    countFinAux N P i <= countFinAux N Q i :=
  countFinAux_mono_lt P Q i (fun u _ => hPQ u)

theorem countFinAux_le_add_steps {N : Nat} (Q : Fin N -> Bool) (i : Nat) :
    ∀ d : Nat, countFinAux N Q i <= countFinAux N Q (i + d)
  | 0 => Nat.le_refl _
  | d + 1 => by
    rw [Nat.add_succ, countFinAux_succ N Q (i + d)]
    exact Nat.le_trans (countFinAux_le_add_steps Q i d) (Nat.le_add_right _ _)

theorem countFinAux_mono_le {N : Nat} (P Q : Fin N -> Bool)
    (hPQ : ∀ u : Fin N, P u = true -> Q u = true) (i : Nat) (hi : i <= N) :
    countFinAux N P i <= countFinAux N Q N := by
  have h1 : countFinAux N P i <= countFinAux N Q i := countFinAux_mono P Q hPQ i
  have h2 := countFinAux_le_add_steps Q i (N - i)
  rw [Nat.add_sub_of_le hi] at h2
  exact Nat.le_trans h1 h2

theorem blueNeighbors_le_vertexDeg {N : Nat} (G : SimpleGraph N)
    (B : Fin N -> Bool) (v : Fin N) :
    blueNeighbors G B v <= vertexDeg G v := by
  unfold blueNeighbors vertexDeg
  apply countFinAux_mono
  intro u hu
  cases hadj : G.adj v u with
  | false =>
    rw [hadj] at hu
    exact Bool.noConfusion hu
  | true => rfl

theorem countFinAux_strict_lt {N : Nat} (P Q : Fin N -> Bool)
    (hPQ : ∀ u : Fin N, P u = true -> Q u = true)
    (w : Fin N) (hPw : P w = false) (hQw : Q w = true) :
    ∀ (i : Nat), w.1 < i -> countFinAux N P i + 1 <= countFinAux N Q i
  | 0, hw => False.elim (Nat.not_lt_zero w.1 hw)
  | i + 1, hw => by
    unfold countFinAux
    cases hbeq : (w.1 == i) with
    | true =>
      have heq : w.1 = i := nat_eq_of_beq hbeq
      cases Nat.decLt i N with
      | isFalse hnot =>
        exact False.elim (hnot (heq ▸ w.2))
      | isTrue hlt =>
        simp only [hlt, ↓reduceDIte]
        have hfin : (⟨i, hlt⟩ : Fin N) = w := Fin.ext heq.symm
        rw [hfin, hPw, hQw]
        dsimp
        rw [Nat.add_zero]
        exact Nat.add_le_add (countFinAux_mono P Q hPQ i) (Nat.le_refl 1)
    | false =>
      have hne : w.1 ≠ i := nat_ne_of_beq_eq_false hbeq
      have hw_lt : w.1 < i := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hw) hne
      have ih := countFinAux_strict_lt P Q hPQ w hPw hQw i hw_lt
      have hterm :
          (if h : i < N then (if P ⟨i, h⟩ then 1 else 0) else 0) <=
          (if h : i < N then (if Q ⟨i, h⟩ then 1 else 0) else 0) := by
        cases Nat.decLt i N with
        | isFalse hnot =>
          simp only [hnot, ↓reduceDIte]
          exact Nat.le_refl 0
        | isTrue hlt =>
          simp only [hlt, ↓reduceDIte]
          exact bool_if_le_of_imp (hPQ ⟨i, hlt⟩)
      rw [Nat.add_right_comm (countFinAux N P i) _ 1]
      exact Nat.add_le_add ih hterm

theorem countFinAux_diff_false {N : Nat} (G : SimpleGraph N) (B : Fin N -> Bool)
    (v w : Fin N) (hBw : B w = false) (hadj : G.adj v w = true) :
    blueNeighbors G B v + 1 <= vertexDeg G v := by
  unfold blueNeighbors vertexDeg
  refine countFinAux_strict_lt (fun u => G.adj v u && B u) (G.adj v) ?_ w ?_ hadj N w.2
  · intro u hu
    cases hvu : G.adj v u with
    | false =>
      rw [hvu] at hu
      exact Bool.noConfusion hu
    | true => rfl
  · rw [hadj, hBw]
    rfl

theorem countFinAux_two_diff_false {N : Nat} (G : SimpleGraph N) (B : Fin N -> Bool)
    (v w1 w2 : Fin N) (hne : w1 ≠ w2)
    (hBw1 : B w1 = false) (hBw2 : B w2 = false)
    (hadj1 : G.adj v w1 = true) (hadj2 : G.adj v w2 = true) :
    blueNeighbors G B v + 2 <= vertexDeg G v := by
  let M : Fin N -> Bool := fun u => G.adj v u && (B u || (u.1 == w1.1))
  have h1 : blueNeighbors G B v + 1 <= countFinAux N M N := by
    unfold blueNeighbors
    refine countFinAux_strict_lt (fun u => G.adj v u && B u) M ?_ w1 ?_ ?_ N w1.2
    · intro u hu
      dsimp [M]
      cases hvu : G.adj v u with
      | false =>
        rw [hvu] at hu
        exact Bool.noConfusion hu
      | true =>
        rw [hvu] at hu
        cases hBu : B u with
        | false =>
          rw [hBu] at hu
          exact Bool.noConfusion hu
        | true => rfl
    · rw [hadj1, hBw1]
      rfl
    · dsimp [M]
      rw [hadj1, hBw1, nat_beq_refl w1.1]
      rfl
  have h2 : countFinAux N M N + 1 <= vertexDeg G v := by
    unfold vertexDeg
    refine countFinAux_strict_lt M (G.adj v) ?_ w2 ?_ hadj2 N w2.2
    · intro u hu
      dsimp [M] at hu
      cases hvu : G.adj v u with
      | false =>
        rw [hvu] at hu
        exact Bool.noConfusion hu
      | true => rfl
    · dsimp [M]
      have hne_val : w2.1 ≠ w1.1 := fun hval => hne (Fin.ext hval.symm)
      rw [hadj2, hBw2, nat_beq_eq_false_of_ne hne_val]
      rfl
  exact Nat.le_trans (Nat.succ_le_succ h1) h2

/-! ### Section 2 (Part B): Universal Immune-Vertex (`deg < r`) Contagion Immunity & Seed Lower Bound -/

theorem immune_no_contagion {N : Nat} (r : Nat) (G : SimpleGraph N)
    (B : Fin N -> Bool) (v : Fin N) (hdeg : vertexDeg G v < r) :
    propStepR r G B v = B v := by
  unfold propStepR
  have hle : blueNeighbors G B v <= vertexDeg G v := blueNeighbors_le_vertexDeg G B v
  have hlt : blueNeighbors G B v < r := Nat.lt_of_le_of_lt hle hdeg
  have hdec : decide (r <= blueNeighbors G B v) = false :=
    decide_eq_false (Nat.not_le_of_gt hlt)
  rw [hdec]
  cases B v <;> rfl

theorem immune_roundStepR_eq {N : Nat} (r : Nat) (G : SimpleGraph N)
    (B : Fin N -> Bool) (src : Option (Fin N)) (v : Fin N) (hdeg : vertexDeg G v < r) :
    roundStepR r G B src v = (B v || srcPred src v) := by
  unfold roundStepR
  rw [immune_no_contagion r G B v hdeg]

theorem immune_runRoundsAuxR_or {N : Nat} (r : Nat) (G : SimpleGraph N) (v : Fin N)
    (hdeg : vertexDeg G v < r) :
    ∀ (seq : List (Option (Fin N))) (B : Fin N -> Bool),
      runRoundsAuxR r G B seq v = true ->
      B v = true ∨ ∃ src, src ∈ seq ∧ srcPred src v = true
  | [], _, h => Or.inl h
  | src :: rest, B, h => by
    unfold runRoundsAuxR at h
    cases immune_runRoundsAuxR_or r G v hdeg rest (roundStepR r G B src) h with
    | inr hrest =>
      rcases hrest with ⟨s, hs_mem, hs_pred⟩
      exact Or.inr ⟨s, List.Mem.tail src hs_mem, hs_pred⟩
    | inl hstep =>
      rw [immune_roundStepR_eq r G B src v hdeg] at hstep
      cases hBv : B v with
      | true => exact Or.inl rfl
      | false =>
        rw [hBv, Bool.false_or] at hstep
        exact Or.inr ⟨src, List.Mem.head rest, hstep⟩

theorem immune_must_be_seeded {N : Nat} (r : Nat) (G : SimpleGraph N)
    (seq : List (Option (Fin N))) (v : Fin N)
    (hdeg : vertexDeg G v < r) (hburn : runRoundsR r G seq v = true) :
    ∃ src, src ∈ seq ∧ srcPred src v = true := by
  unfold runRoundsR at hburn
  cases immune_runRoundsAuxR_or r G v hdeg seq (fun _ => false) hburn with
  | inl hfalse => exact Bool.noConfusion hfalse
  | inr hex => exact hex

def seededIn {N : Nat} : List (Option (Fin N)) -> Fin N -> Bool
  | [], _ => false
  | src :: rest, v => srcPred src v || seededIn rest v

def seedHits {N : Nat} (P : Fin N -> Bool) (src : Option (Fin N)) : Bool :=
  match src with
  | none => false
  | some s => P s

def countSeeds {N : Nat} (P : Fin N -> Bool) : List (Option (Fin N)) -> Nat
  | [] => 0
  | src :: rest => (if seedHits P src then 1 else 0) + countSeeds P rest

theorem seededIn_of_mem {N : Nat} (v : Fin N) :
    ∀ (seq : List (Option (Fin N))) (src : Option (Fin N)),
      src ∈ seq -> srcPred src v = true -> seededIn seq v = true
  | [], _, hmem, _ => nomatch hmem
  | s :: rest, _, hmem, hpred => by
    unfold seededIn
    cases hmem with
    | head =>
      rw [hpred]
      rfl
    | tail _ htail =>
      rw [seededIn_of_mem v rest _ htail hpred]
      cases srcPred s v <;> rfl

theorem mem_of_seededIn {N : Nat} (v : Fin N) :
    ∀ (seq : List (Option (Fin N))),
      seededIn seq v = true -> ∃ src, src ∈ seq ∧ srcPred src v = true
  | [], h => Bool.noConfusion h
  | s :: rest, h => by
    unfold seededIn at h
    cases hs : srcPred s v with
    | true => exact ⟨s, List.Mem.head rest, hs⟩
    | false =>
      rw [hs, Bool.false_or] at h
      rcases mem_of_seededIn v rest h with ⟨src, hmem, hpred⟩
      exact ⟨src, List.Mem.tail s hmem, hpred⟩

theorem countSeeds_le_length {N : Nat} (P : Fin N -> Bool) :
    ∀ seq : List (Option (Fin N)), countSeeds P seq <= seq.length
  | [] => Nat.le_refl 0
  | src :: rest => by
    unfold countSeeds
    have ih := countSeeds_le_length P rest
    have h1 : (if seedHits P src then 1 else 0) <= 1 := by
      cases seedHits P src with
      | false => exact Nat.zero_le 1
      | true => exact Nat.le_refl 1
    rw [List.length_cons, Nat.add_comm (rest.length) 1]
    exact Nat.add_le_add h1 ih

theorem countFinAux_single_diff {N : Nat} (P Q : Fin N -> Bool) (s : Fin N)
    (hdiff : ∀ u : Fin N, u.1 ≠ s.1 -> P u = Q u) :
    ∀ i : Nat, countFinAux N P i <= countFinAux N Q i + 1
  | 0 => Nat.zero_le 1
  | i + 1 => by
    unfold countFinAux
    cases hbeq : (i == s.1) with
    | true =>
      have heq : i = s.1 := nat_eq_of_beq hbeq
      have hpre : countFinAux N P i = countFinAux N Q i :=
        countFinAux_congr_lt P Q i (fun u hu => hdiff u (Nat.ne_of_lt (heq ▸ hu)))
      rw [hpre]
      have hP1 : (if h : i < N then (if P ⟨i, h⟩ then 1 else 0) else 0) <= 1 := by
        cases Nat.decLt i N with
        | isFalse hnot =>
          simp only [hnot, ↓reduceDIte]
          exact Nat.zero_le 1
        | isTrue hlt =>
          simp only [hlt, ↓reduceDIte]
          cases P ⟨i, hlt⟩ with
          | false => exact Nat.zero_le 1
          | true => exact Nat.le_refl 1
      exact Nat.le_trans
        (Nat.add_le_add (Nat.le_refl (countFinAux N Q i)) hP1)
        (Nat.add_le_add (Nat.le_add_right (countFinAux N Q i) _) (Nat.le_refl 1))
    | false =>
      have hne : i ≠ s.1 := nat_ne_of_beq_eq_false hbeq
      have ih := countFinAux_single_diff P Q s hdiff i
      have hsame :
          (if h : i < N then (if P ⟨i, h⟩ then 1 else 0) else 0) =
          (if h : i < N then (if Q ⟨i, h⟩ then 1 else 0) else 0) := by
        cases Nat.decLt i N with
        | isFalse hnot =>
          simp only [hnot, ↓reduceDIte]
        | isTrue hlt =>
          simp only [hlt, ↓reduceDIte]
          rw [hdiff ⟨i, hlt⟩ hne]
      rw [hsame, Nat.add_right_comm (countFinAux N Q i) _ 1]
      exact Nat.add_le_add ih (Nat.le_refl _)

theorem countFinAux_seededIn_le_countSeeds {N : Nat} (P : Fin N -> Bool) :
    ∀ seq : List (Option (Fin N)),
      countFinAux N (fun v => P v && seededIn seq v) N <= countSeeds P seq
  | [] => by
    unfold countSeeds
    have h0 : countFinAux N (fun v => P v && seededIn [] v) N = 0 :=
      countFinAux_all_false _ (fun v => by unfold seededIn; cases P v <;> rfl) N
    rw [h0]
    exact Nat.le_refl 0
  | none :: rest => by
    change countFinAux N (fun v => P v && (false || seededIn rest v)) N <=
      0 + countSeeds P rest
    rw [Nat.zero_add]
    have hcongr :
        countFinAux N (fun v => P v && (false || seededIn rest v)) N =
        countFinAux N (fun v => P v && seededIn rest v) N :=
      countFinAux_congr _ _ (fun v => by rw [Bool.false_or]) N
    rw [hcongr]
    exact countFinAux_seededIn_le_countSeeds P rest
  | some s :: rest => by
    cases hPs : P s with
    | false =>
      change countFinAux N (fun v => P v && ((s.1 == v.1) || seededIn rest v)) N <=
        (if P s then 1 else 0) + countSeeds P rest
      rw [hPs]
      dsimp
      rw [Nat.zero_add]
      have hcongr :
          countFinAux N (fun v => P v && ((s.1 == v.1) || seededIn rest v)) N =
          countFinAux N (fun v => P v && seededIn rest v) N := by
        apply countFinAux_congr
        intro v
        cases hbeq : (s.1 == v.1) with
        | false => rw [Bool.false_or]
        | true =>
          have hsv : s = v := fin_eq_of_val_beq hbeq
          rw [<- hsv, hPs]
          rfl
      rw [hcongr]
      exact countFinAux_seededIn_le_countSeeds P rest
    | true =>
      change countFinAux N (fun v => P v && ((s.1 == v.1) || seededIn rest v)) N <=
        (if P s then 1 else 0) + countSeeds P rest
      rw [hPs]
      dsimp
      rw [Nat.add_comm 1 (countSeeds P rest)]
      have hstep :
          countFinAux N (fun v => P v && ((s.1 == v.1) || seededIn rest v)) N <=
          countFinAux N (fun v => P v && seededIn rest v) N + 1 := by
        apply countFinAux_single_diff _ _ s
        intro u hne
        rw [nat_beq_eq_false_of_ne (Ne.symm hne), Bool.false_or]
      exact Nat.le_trans hstep
        (Nat.add_le_add (countFinAux_seededIn_le_countSeeds P rest) (Nat.le_refl 1))

theorem immune_burned_le_countSeeds {N : Nat} (r : Nat) (G : SimpleGraph N)
    (seq : List (Option (Fin N))) :
    countFinAux N (fun v => decide (vertexDeg G v < r) && runRoundsR r G seq v) N <=
    countSeeds (fun v => decide (vertexDeg G v < r)) seq := by
  have hmono :
      countFinAux N (fun v => decide (vertexDeg G v < r) && runRoundsR r G seq v) N <=
      countFinAux N (fun v => decide (vertexDeg G v < r) && seededIn seq v) N := by
    apply countFinAux_mono
    intro v hv
    cases hdec : decide (vertexDeg G v < r) with
    | false =>
      rw [hdec] at hv
      exact Bool.noConfusion hv
    | true =>
      rw [hdec, Bool.true_and] at hv
      rw [Bool.true_and]
      rcases immune_must_be_seeded r G seq v (of_decide_eq_true hdec) hv with ⟨src, hmem, hpred⟩
      exact seededIn_of_mem v seq src hmem hpred
  exact Nat.le_trans hmono (countFinAux_seededIn_le_countSeeds _ seq)

theorem immune_burned_le_seq_length {N : Nat} (r : Nat) (G : SimpleGraph N)
    (seq : List (Option (Fin N))) :
    countFinAux N (fun v => decide (vertexDeg G v < r) && runRoundsR r G seq v) N <=
    seq.length :=
  Nat.le_trans (immune_burned_le_countSeeds r G seq)
    (countSeeds_le_length (fun v => decide (vertexDeg G v < r)) seq)

theorem immune_lower_bound_of_burnsInR {N : Nat} (r k : Nat) (G : SimpleGraph N)
    (hburn : BurnsInR G r k) :
    countFinAux N (fun v => decide (vertexDeg G v < r)) N <= k := by
  rcases hburn with ⟨seq, hlen, hall⟩
  have hcongr :
      countFinAux N (fun v => decide (vertexDeg G v < r)) N =
      countFinAux N (fun v => decide (vertexDeg G v < r) && runRoundsR r G seq v) N := by
    apply countFinAux_congr
    intro v
    rw [hall v, Bool.and_true]
  rw [hcongr, <- hlen]
  exact immune_burned_le_seq_length r G seq

/-! ### Section 3 (Part C): Mutual-Deadlock Pairs, Disjoint-Pair Bounds & Degree-`<= r` Cycles -/

theorem deg_le_r_white_neighbor_no_contagion {N : Nat} (r : Nat) (G : SimpleGraph N)
    (B : Fin N -> Bool) (u v : Fin N)
    (hadj : G.adj u v = true) (hdeg : vertexDeg G u <= r)
    (hBu : B u = false) (hBv : B v = false) :
    propStepR r G B u = false := by
  unfold propStepR
  have hdiff : blueNeighbors G B u + 1 <= vertexDeg G u :=
    countFinAux_diff_false G B u v hBv hadj
  have hlt : blueNeighbors G B u < r := Nat.lt_of_lt_of_le hdiff hdeg
  rw [hBu, decide_eq_false (Nat.not_le_of_gt hlt)]
  rfl

theorem mutual_deadlock_roundStepR {N : Nat} (r : Nat) (G : SimpleGraph N)
    (B : Fin N -> Bool) (src : Option (Fin N)) (u v : Fin N)
    (hadj_uv : G.adj u v = true) (hadj_vu : G.adj v u = true)
    (hdu : vertexDeg G u <= r) (hdv : vertexDeg G v <= r)
    (hBu : B u = false) (hBv : B v = false)
    (hsu : srcPred src u = false) (hsv : srcPred src v = false) :
    roundStepR r G B src u = false ∧ roundStepR r G B src v = false := by
  constructor
  · unfold roundStepR
    rw [deg_le_r_white_neighbor_no_contagion r G B u v hadj_uv hdu hBu hBv, hsu]
    rfl
  · unfold roundStepR
    rw [deg_le_r_white_neighbor_no_contagion r G B v u hadj_vu hdv hBv hBu, hsv]
    rfl

theorem mutual_deadlock_pair_forever_white_aux {N : Nat} (r : Nat) (G : SimpleGraph N)
    (u v : Fin N)
    (hadj_uv : G.adj u v = true) (hadj_vu : G.adj v u = true)
    (hdu : vertexDeg G u <= r) (hdv : vertexDeg G v <= r) :
    ∀ (seq : List (Option (Fin N))) (B : Fin N -> Bool),
      B u = false -> B v = false ->
      (∀ src, src ∈ seq -> srcPred src u = false ∧ srcPred src v = false) ->
      runRoundsAuxR r G B seq u = false ∧ runRoundsAuxR r G B seq v = false
  | [], _, hBu, hBv, _ => ⟨hBu, hBv⟩
  | src :: rest, B, hBu, hBv, hno => by
    unfold runRoundsAuxR
    have hhead := hno src (List.Mem.head rest)
    have hstep := mutual_deadlock_roundStepR r G B src u v
      hadj_uv hadj_vu hdu hdv hBu hBv hhead.1 hhead.2
    exact mutual_deadlock_pair_forever_white_aux r G u v hadj_uv hadj_vu hdu hdv
      rest (roundStepR r G B src) hstep.1 hstep.2
      (fun s hs => hno s (List.Mem.tail src hs))

theorem mutual_deadlock_pair_forever_white {N : Nat} (r : Nat) (G : SimpleGraph N)
    (u v : Fin N) (seq : List (Option (Fin N)))
    (hadj_uv : G.adj u v = true) (hadj_vu : G.adj v u = true)
    (hdu : vertexDeg G u <= r) (hdv : vertexDeg G v <= r)
    (hno : ∀ src, src ∈ seq -> srcPred src u = false ∧ srcPred src v = false) :
    runRoundsR r G seq u = false ∧ runRoundsR r G seq v = false :=
  mutual_deadlock_pair_forever_white_aux r G u v hadj_uv hadj_vu hdu hdv
    seq (fun _ => false) rfl rfl hno

theorem adj_deg_le_r_not_both_unseeded {N : Nat} (r : Nat) (G : SimpleGraph N)
    (B : Fin N -> Bool) (u v : Fin N) (seq : List (Option (Fin N)))
    (hadj_uv : G.adj u v = true) (hadj_vu : G.adj v u = true)
    (hdu : vertexDeg G u <= r) (hdv : vertexDeg G v <= r)
    (hBu : B u = false) (hBv : B v = false)
    (hno : ∀ src, src ∈ seq -> srcPred src u = false ∧ srcPred src v = false) :
    (runRoundsAuxR r G B seq u || runRoundsAuxR r G B seq v) = false ∧
    (runRoundsAuxR r G B seq u && runRoundsAuxR r G B seq v) = false := by
  have h := mutual_deadlock_pair_forever_white_aux r G u v hadj_uv hadj_vu hdu hdv
    seq B hBu hBv hno
  rw [h.1, h.2]
  exact ⟨rfl, rfl⟩

theorem adj_deg_le_r_must_seed_one {N : Nat} (r : Nat) (G : SimpleGraph N)
    (u v : Fin N) (seq : List (Option (Fin N)))
    (hadj_uv : G.adj u v = true) (hadj_vu : G.adj v u = true)
    (hdu : vertexDeg G u <= r) (hdv : vertexDeg G v <= r)
    (hburn : (runRoundsR r G seq u || runRoundsR r G seq v) = true) :
    ∃ src, src ∈ seq ∧ (srcPred src u = true ∨ srcPred src v = true) := by
  cases hsu : seededIn seq u with
  | true =>
    rcases mem_of_seededIn u seq hsu with ⟨src, hmem, hpu⟩
    exact ⟨src, hmem, Or.inl hpu⟩
  | false =>
    cases hsv : seededIn seq v with
    | true =>
      rcases mem_of_seededIn v seq hsv with ⟨src, hmem, hpv⟩
      exact ⟨src, hmem, Or.inr hpv⟩
    | false =>
      have hno : ∀ src, src ∈ seq -> srcPred src u = false ∧ srcPred src v = false := by
        intro src hmem
        constructor
        · cases hpu : srcPred src u with
          | false => rfl
          | true =>
            have htrue := seededIn_of_mem u seq src hmem hpu
            rw [hsu] at htrue
            exact Bool.noConfusion htrue
        · cases hpv : srcPred src v with
          | false => rfl
          | true =>
            have htrue := seededIn_of_mem v seq src hmem hpv
            rw [hsv] at htrue
            exact Bool.noConfusion htrue
      have hwhite := mutual_deadlock_pair_forever_white r G u v seq
        hadj_uv hadj_vu hdu hdv hno
      rw [hwhite.1, hwhite.2] at hburn
      exact Bool.noConfusion hburn

theorem unseeded_deg_le_r_core_forever_white_aux {N : Nat} (r : Nat) (G : SimpleGraph N)
    (S : Fin N -> Bool)
    (hdeg : ∀ v : Fin N, S v = true -> vertexDeg G v <= r)
    (hcore : ∀ v : Fin N, S v = true -> ∃ w : Fin N, S w = true ∧ G.adj v w = true) :
    ∀ (seq : List (Option (Fin N))) (B : Fin N -> Bool),
      (∀ v : Fin N, S v = true -> B v = false) ->
      countSeeds S seq = 0 ->
      ∀ v : Fin N, S v = true -> runRoundsAuxR r G B seq v = false
  | [], _, hB, _, v, hSv => hB v hSv
  | src :: rest, B, hB, hseeds, v, hSv => by
    unfold countSeeds at hseeds
    have hhit : seedHits S src = false := by
      cases hh : seedHits S src with
      | false => rfl
      | true =>
        rw [hh] at hseeds
        dsimp at hseeds
        rw [Nat.one_add] at hseeds
        exact False.elim (Nat.succ_ne_zero _ hseeds)
    have hrest : countSeeds S rest = 0 := by
      rw [hhit] at hseeds
      dsimp at hseeds
      rw [Nat.zero_add] at hseeds
      exact hseeds
    have hB_next : ∀ u : Fin N, S u = true -> roundStepR r G B src u = false := by
      intro u hSu
      rcases hcore u hSu with ⟨w, hSw, hadj_uw⟩
      have hprop : propStepR r G B u = false :=
        deg_le_r_white_neighbor_no_contagion r G B u w hadj_uw (hdeg u hSu) (hB u hSu) (hB w hSw)
      have hsrc : srcPred src u = false := by
        cases src with
        | none => rfl
        | some s =>
          unfold srcPred
          dsimp
          unfold seedHits at hhit
          dsimp at hhit
          cases hbeq : (s.1 == u.1) with
          | false => rfl
          | true =>
            have hsu : s = u := fin_eq_of_val_beq hbeq
            rw [hsu, hSu] at hhit
            exact Bool.noConfusion hhit
      unfold roundStepR
      rw [hprop, hsrc]
      rfl
    unfold runRoundsAuxR
    exact unseeded_deg_le_r_core_forever_white_aux r G S hdeg hcore
      rest (roundStepR r G B src) hB_next hrest v hSv

theorem unseeded_deg_le_r_core_forever_white {N : Nat} (r : Nat) (G : SimpleGraph N)
    (S : Fin N -> Bool) (seq : List (Option (Fin N)))
    (hdeg : ∀ v : Fin N, S v = true -> vertexDeg G v <= r)
    (hcore : ∀ v : Fin N, S v = true -> ∃ w : Fin N, S w = true ∧ G.adj v w = true)
    (hseeds : countSeeds S seq = 0) :
    ∀ v : Fin N, S v = true -> runRoundsR r G seq v = false :=
  unseeded_deg_le_r_core_forever_white_aux r G S hdeg hcore seq (fun _ => false)
    (fun _ _ => rfl) hseeds

def pairPred {N : Nat} (e : Fin N × Fin N) (w : Fin N) : Bool :=
  (w.1 == e.1.1) || (w.1 == e.2.1)

def pairListSupport {N : Nat} : List (Fin N × Fin N) -> (Fin N -> Bool)
  | [] => fun _ => false
  | e :: rest => fun w => pairPred e w || pairListSupport rest w

def IsDeadlockPair {N : Nat} (r : Nat) (G : SimpleGraph N) (e : Fin N × Fin N) : Prop :=
  G.adj e.1 e.2 = true ∧ G.adj e.2 e.1 = true ∧
  vertexDeg G e.1 <= r ∧ vertexDeg G e.2 <= r

def PairsVertexDisjoint {N : Nat} : List (Fin N × Fin N) -> Prop
  | [] => True
  | e :: rest =>
    (∀ f, f ∈ rest -> e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ∧
    PairsVertexDisjoint rest

theorem countSeeds_mono {N : Nat} (P Q : Fin N -> Bool)
    (hPQ : ∀ w : Fin N, P w = true -> Q w = true) :
    ∀ seq : List (Option (Fin N)), countSeeds P seq <= countSeeds Q seq
  | [] => Nat.le_refl 0
  | src :: rest => by
    unfold countSeeds
    have hhead : (if seedHits P src then 1 else 0) <= (if seedHits Q src then 1 else 0) := by
      apply bool_if_le_of_imp
      cases src with
      | none => intro h; exact h
      | some s => exact hPQ s
    exact Nat.add_le_add hhead (countSeeds_mono P Q hPQ rest)

theorem countSeeds_disjoint_or {N : Nat} (P Q : Fin N -> Bool)
    (hdisj : ∀ w : Fin N, P w = true -> Q w = true -> False) :
    ∀ seq : List (Option (Fin N)),
      countSeeds (fun w => P w || Q w) seq = countSeeds P seq + countSeeds Q seq
  | [] => rfl
  | src :: rest => by
    unfold countSeeds
    rw [countSeeds_disjoint_or P Q hdisj rest]
    have hhead :
        (if seedHits (fun w => P w || Q w) src then 1 else 0) =
        (if seedHits P src then 1 else 0) + (if seedHits Q src then 1 else 0) := by
      cases src with
      | none => rfl
      | some s =>
        unfold seedHits
        dsimp
        exact bool_if_or_disjoint (hdisj s)
    rw [hhead, Nat.add_assoc, Nat.add_left_comm (if seedHits Q src then 1 else 0),
        <- Nat.add_assoc]

theorem countSeeds_pos_of_mem {N : Nat} (P : Fin N -> Bool) :
    ∀ (seq : List (Option (Fin N))) (src : Option (Fin N)),
      src ∈ seq -> seedHits P src = true -> 1 <= countSeeds P seq
  | [], _, hmem, _ => nomatch hmem
  | s :: rest, _, hmem, hhit => by
    unfold countSeeds
    cases hmem with
    | head =>
      rw [hhit]
      dsimp
      rw [Nat.one_add]
      exact Nat.succ_le_succ (Nat.zero_le _)
    | tail _ htail =>
      exact Nat.le_trans (countSeeds_pos_of_mem P rest _ htail hhit)
        (Nat.le_add_left _ _)

theorem deadlock_pair_countSeeds_pos {N : Nat} (r : Nat) (G : SimpleGraph N)
    (e : Fin N × Fin N) (seq : List (Option (Fin N)))
    (hpair : IsDeadlockPair r G e)
    (hburn : (runRoundsR r G seq e.1 || runRoundsR r G seq e.2) = true) :
    1 <= countSeeds (pairPred e) seq := by
  rcases hpair with ⟨huv, hvu, hdu, hdv⟩
  rcases adj_deg_le_r_must_seed_one r G e.1 e.2 seq huv hvu hdu hdv hburn with ⟨src, hmem, hor⟩
  apply countSeeds_pos_of_mem (pairPred e) seq src hmem
  cases src with
  | none =>
    cases hor with
    | inl h => exact Bool.noConfusion h
    | inr h => exact Bool.noConfusion h
  | some s =>
    unfold seedHits pairPred
    dsimp
    cases hor with
    | inl h1 =>
      unfold srcPred at h1
      dsimp at h1
      have hs : s = e.1 := fin_eq_of_val_beq h1
      rw [hs, nat_beq_refl e.1.1]
      rfl
    | inr h2 =>
      unfold srcPred at h2
      dsimp at h2
      have hs : s = e.2 := fin_eq_of_val_beq h2
      rw [hs, nat_beq_refl e.2.1]
      cases (e.2.1 == e.1.1) <;> rfl

theorem pairPred_disjoint_pairListSupport {N : Nat} (e : Fin N × Fin N) :
    ∀ (rest : List (Fin N × Fin N)),
      (∀ f, f ∈ rest -> e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ->
      ∀ w : Fin N, pairPred e w = true -> pairListSupport rest w = true -> False
  | [], _, _, _, hsup => Bool.noConfusion hsup
  | f :: tail, hne, w, he, hsup => by
    unfold pairListSupport at hsup
    cases hfw : pairPred f w with
    | false =>
      rw [hfw, Bool.false_or] at hsup
      exact pairPred_disjoint_pairListSupport e tail
        (fun g hg => hne g (List.Mem.tail f hg)) w he hsup
    | true =>
      have hdisj := hne f (List.Mem.head tail)
      unfold pairPred at he hfw
      cases hwe1 : (w.1 == e.1.1) with
      | true =>
        have hw1 : w = e.1 := fin_eq_of_val_beq hwe1
        cases hwf1 : (w.1 == f.1.1) with
        | true => exact hdisj.1 (hw1.symm.trans (fin_eq_of_val_beq hwf1))
        | false =>
          rw [hwf1, Bool.false_or] at hfw
          exact hdisj.2.1 (hw1.symm.trans (fin_eq_of_val_beq hfw))
      | false =>
        rw [hwe1, Bool.false_or] at he
        have hw2 : w = e.2 := fin_eq_of_val_beq he
        cases hwf1 : (w.1 == f.1.1) with
        | true => exact hdisj.2.2.1 (hw2.symm.trans (fin_eq_of_val_beq hwf1))
        | false =>
          rw [hwf1, Bool.false_or] at hfw
          exact hdisj.2.2.2 (hw2.symm.trans (fin_eq_of_val_beq hfw))

theorem disjoint_deadlock_pairs_support_bound {N : Nat} (r : Nat) (G : SimpleGraph N)
    (seq : List (Option (Fin N))) :
    ∀ (pairs : List (Fin N × Fin N)),
      PairsVertexDisjoint pairs ->
      (∀ e, e ∈ pairs -> IsDeadlockPair r G e) ->
      (∀ e, e ∈ pairs -> (runRoundsR r G seq e.1 || runRoundsR r G seq e.2) = true) ->
      pairs.length <= countSeeds (pairListSupport pairs) seq
  | [], _, _, _ => Nat.zero_le _
  | e :: rest, hdisj, hpairs, hburned => by
    rcases hdisj with ⟨hne, hrest_disj⟩
    unfold pairListSupport
    rw [countSeeds_disjoint_or (pairPred e) (pairListSupport rest)
        (pairPred_disjoint_pairListSupport e rest hne) seq]
    have h1 : 1 <= countSeeds (pairPred e) seq :=
      deadlock_pair_countSeeds_pos r G e seq
        (hpairs e (List.Mem.head rest))
        (hburned e (List.Mem.head rest))
    have ih := disjoint_deadlock_pairs_support_bound r G seq rest hrest_disj
      (fun f hf => hpairs f (List.Mem.tail e hf))
      (fun f hf => hburned f (List.Mem.tail e hf))
    rw [List.length_cons, Nat.add_comm rest.length 1]
    exact Nat.add_le_add h1 ih

theorem pairListSupport_sub_of_endpoints {N : Nat} (P : Fin N -> Bool) :
    ∀ (pairs : List (Fin N × Fin N)),
      (∀ e, e ∈ pairs -> P e.1 = true ∧ P e.2 = true) ->
      ∀ w : Fin N, pairListSupport pairs w = true -> P w = true
  | [], _, _, h => Bool.noConfusion h
  | e :: rest, hend, w, h => by
    unfold pairListSupport at h
    cases hew : pairPred e w with
    | true =>
      have hPe := hend e (List.Mem.head rest)
      unfold pairPred at hew
      cases h1 : (w.1 == e.1.1) with
      | true =>
        rw [fin_eq_of_val_beq h1]
        exact hPe.1
      | false =>
        rw [h1, Bool.false_or] at hew
        rw [fin_eq_of_val_beq hew]
        exact hPe.2
    | false =>
      rw [hew, Bool.false_or] at h
      exact pairListSupport_sub_of_endpoints P rest
        (fun f hf => hend f (List.Mem.tail e hf)) w h

theorem disjoint_deadlock_pairs_seed_lower_bound {N : Nat} (r : Nat) (G : SimpleGraph N)
    (P : Fin N -> Bool) (seq : List (Option (Fin N)))
    (pairs : List (Fin N × Fin N))
    (hdisj : PairsVertexDisjoint pairs)
    (hpairs : ∀ e, e ∈ pairs -> IsDeadlockPair r G e)
    (hend : ∀ e, e ∈ pairs -> P e.1 = true ∧ P e.2 = true)
    (hburned : ∀ e, e ∈ pairs -> (runRoundsR r G seq e.1 || runRoundsR r G seq e.2) = true) :
    pairs.length <= countSeeds P seq ∧ pairs.length <= seq.length := by
  have hsup : pairs.length <= countSeeds (pairListSupport pairs) seq :=
    disjoint_deadlock_pairs_support_bound r G seq pairs hdisj hpairs hburned
  have hsub : countSeeds (pairListSupport pairs) seq <= countSeeds P seq :=
    countSeeds_mono _ P (pairListSupport_sub_of_endpoints P pairs hend) seq
  have hP : pairs.length <= countSeeds P seq := Nat.le_trans hsup hsub
  exact ⟨hP, Nat.le_trans hP (countSeeds_le_length P seq)⟩

theorem disjoint_deadlock_pairs_burnsInR_lower_bound {N : Nat} (r k : Nat) (G : SimpleGraph N)
    (pairs : List (Fin N × Fin N))
    (hdisj : PairsVertexDisjoint pairs)
    (hpairs : ∀ e, e ∈ pairs -> IsDeadlockPair r G e)
    (hburn : BurnsInR G r k) :
    pairs.length <= k := by
  rcases hburn with ⟨seq, hlen, hall⟩
  have h := disjoint_deadlock_pairs_seed_lower_bound r G (fun _ => true) seq pairs
    hdisj hpairs (fun _ _ => ⟨rfl, rfl⟩)
    (fun e _ => by rw [hall e.1]; rfl)
  rw [<- hlen]
  exact h.2

/-! ### Degree-`<= r` Cycle White-Arc Locking & `ceil(n / 2)` (`(n + 1) / 2`) Seed Bound -/

def countRange (P : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | m + 1 => countRange P m + (if P m then 1 else 0)

theorem countRange_succ (P : Nat -> Bool) (m : Nat) :
    countRange P (m + 1) = countRange P m + (if P m then 1 else 0) := rfl

theorem countRange_const_true (P : Nat -> Bool) :
    ∀ (d : Nat), (∀ i : Nat, i < d -> P i = true) -> countRange P d = d
  | 0, _ => rfl
  | d + 1, hall => by
    unfold countRange
    rw [countRange_const_true P d (fun i hi => hall i (Nat.lt_succ_of_lt hi)),
        hall d (Nat.lt_succ_self d)]
    rfl

theorem mod_succ_eq_succ_mod (x n : Nat) : ((x % n) + 1) % n = (x + 1) % n := by
  rw [Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]

theorem cycle_unseeded_arc_ge2_forever_white {N : Nat} (r n s L : Nat) (G : SimpleGraph N)
    (cyc : Nat -> Fin N) (seq : List (Option (Fin N)))
    (hn : 1 <= n) (hL : 2 <= L)
    (hdeg : ∀ i : Nat, i < n -> vertexDeg G (cyc i) <= r)
    (hadj : ∀ i : Nat, i < n ->
      G.adj (cyc i) (cyc ((i + 1) % n)) = true ∧ G.adj (cyc ((i + 1) % n)) (cyc i) = true)
    (harc_unseeded : ∀ t : Nat, t < L ->
      ∀ src, src ∈ seq -> srcPred src (cyc ((s + t) % n)) = false) :
    ∀ t : Nat, t < L -> runRoundsR r G seq (cyc ((s + t) % n)) = false := by
  intro t ht
  have hn_pos : 0 < n := hn
  cases t with
  | zero =>
    have i0_lt : (s + 0) % n < n := Nat.mod_lt _ hn_pos
    have hstep_idx : ((s + 0) % n + 1) % n = (s + 1) % n := by
      rw [mod_succ_eq_succ_mod, Nat.add_zero]
    have hadj0 := hadj ((s + 0) % n) i0_lt
    rw [hstep_idx] at hadj0
    have hno01 : ∀ src, src ∈ seq ->
        srcPred src (cyc ((s + 0) % n)) = false ∧ srcPred src (cyc ((s + 1) % n)) = false :=
      fun src hmem => ⟨harc_unseeded 0 ht src hmem,
                       harc_unseeded 1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hL) src hmem⟩
    exact (mutual_deadlock_pair_forever_white r G (cyc ((s + 0) % n)) (cyc ((s + 1) % n)) seq
      hadj0.1 hadj0.2
      (hdeg _ i0_lt) (hdeg _ (Nat.mod_lt _ hn_pos)) hno01).1
  | succ t0 =>
    have it0_lt : (s + t0) % n < n := Nat.mod_lt _ hn_pos
    have hstep_idx : ((s + t0) % n + 1) % n = (s + (t0 + 1)) % n := by
      rw [mod_succ_eq_succ_mod, Nat.add_assoc]
    have hadj_t0 := hadj ((s + t0) % n) it0_lt
    rw [hstep_idx] at hadj_t0
    have ht0_lt : t0 < L := Nat.lt_of_succ_lt ht
    have hno_pair : ∀ src, src ∈ seq ->
        srcPred src (cyc ((s + t0) % n)) = false ∧
        srcPred src (cyc ((s + (t0 + 1)) % n)) = false :=
      fun src hmem => ⟨harc_unseeded t0 ht0_lt src hmem, harc_unseeded (t0 + 1) ht src hmem⟩
    exact (mutual_deadlock_pair_forever_white r G
      (cyc ((s + t0) % n)) (cyc ((s + (t0 + 1)) % n)) seq
      hadj_t0.1 hadj_t0.2
      (hdeg _ it0_lt) (hdeg _ (Nat.mod_lt _ hn_pos)) hno_pair).2

theorem countRange_shift_prefix (A : Nat -> Bool) (n : Nat) :
    ∀ m : Nat, m < n ->
      countRange (fun i => A ((i + 1) % n)) m + (if A 0 then 1 else 0) =
      countRange A (m + 1)
  | 0, _ => rfl
  | k + 1, hk => by
    unfold countRange
    have hk_lt : k < n := Nat.lt_of_succ_lt hk
    have ih := countRange_shift_prefix A n k hk_lt
    have hmod : (k + 1) % n = k + 1 := Nat.mod_eq_of_lt hk
    rw [hmod, Nat.add_right_comm (countRange (fun i => A ((i + 1) % n)) k) _ _, ih]

theorem countRange_shift_cycle_eq (A : Nat -> Bool) (n : Nat) (hn : 1 <= n) :
    countRange (fun i => A ((i + 1) % n)) n = countRange A n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero 0 hn)
  | succ m =>
    rw [countRange_succ (fun i => A ((i + 1) % (m + 1))) m,
        Nat.mod_self,
        countRange_shift_prefix A (m + 1) m (Nat.lt_succ_self m)]

theorem countRange_adj_or_sum_ge (A : Nat -> Bool) (n : Nat)
    (hor : ∀ i : Nat, i < n -> (A i || A ((i + 1) % n)) = true) :
    ∀ m : Nat, m <= n ->
      m <= countRange A m + countRange (fun i => A ((i + 1) % n)) m
  | 0, _ => Nat.zero_le 0
  | k + 1, hkn => by
    unfold countRange
    have ih := countRange_adj_or_sum_ge A n hor k (Nat.le_of_succ_le hkn)
    have hpair : 1 <= (if A k then 1 else 0) + (if A ((k + 1) % n) then 1 else 0) := by
      have hk := hor k hkn
      cases h1 : A k <;> cases h2 : A ((k + 1) % n)
      · rw [h1, h2] at hk
        exact Bool.noConfusion hk
      · exact Nat.le_refl 1
      · exact Nat.le_refl 1
      · exact Nat.le_succ 1
    have hsum := Nat.add_le_add ih hpair
    omega

theorem countRange_no_adj_false_cycle (A : Nat -> Bool) (n : Nat) (hn : 1 <= n)
    (hor : ∀ i : Nat, i < n -> (A i || A ((i + 1) % n)) = true) :
    n <= 2 * countRange A n ∧ (n + 1) / 2 <= countRange A n := by
  have hsum := countRange_adj_or_sum_ge A n hor n (Nat.le_refl n)
  rw [countRange_shift_cycle_eq A n hn] at hsum
  omega

def seenPrefix {N : Nat} (cyc : Nat -> Fin N) : Nat -> Fin N -> Bool
  | 0, _ => false
  | m + 1, v => seenPrefix cyc m v || (v.1 == (cyc m).1)

theorem mem_prefix_of_seenPrefix {N : Nat} (cyc : Nat -> Fin N) :
    ∀ (m : Nat) (v : Fin N),
      seenPrefix cyc m v = true -> ∃ i : Nat, i < m ∧ v = cyc i
  | 0, _, h => Bool.noConfusion h
  | m + 1, v, h => by
    unfold seenPrefix at h
    cases hprev : seenPrefix cyc m v with
    | true =>
      rcases mem_prefix_of_seenPrefix cyc m v hprev with ⟨i, hi, hvi⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hvi⟩
    | false =>
      rw [hprev, Bool.false_or] at h
      exact ⟨m, Nat.lt_succ_self m, fin_eq_of_val_beq h⟩

theorem countRange_comp_le_countFinAux_seen {N : Nat} (Q : Fin N -> Bool)
    (cyc : Nat -> Fin N) :
    ∀ m : Nat,
      (∀ i j : Nat, i < m -> j < m -> cyc i = cyc j -> i = j) ->
      countRange (fun i => Q (cyc i)) m <=
      countFinAux N (fun v => Q v && seenPrefix cyc m v) N
  | 0, _ => Nat.zero_le _
  | m + 1, hinj => by
    unfold countRange
    have ih := countRange_comp_le_countFinAux_seen Q cyc m
      (fun i j hi hj => hinj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj))
    cases hQm : Q (cyc m) with
    | false =>
      rw [Nat.add_zero]
      have hmono :
          countFinAux N (fun v => Q v && seenPrefix cyc m v) N <=
          countFinAux N (fun v => Q v && seenPrefix cyc (m + 1) v) N := by
        apply countFinAux_mono
        intro v hv
        unfold seenPrefix
        cases hQ : Q v with
        | false =>
          rw [hQ] at hv
          exact Bool.noConfusion hv
        | true =>
          rw [hQ, Bool.true_and] at hv
          rw [Bool.true_and, hv]
          rfl
      exact Nat.le_trans ih hmono
    | true =>
      dsimp
      have hfresh : seenPrefix cyc m (cyc m) = false := by
        cases hs : seenPrefix cyc m (cyc m) with
        | false => rfl
        | true =>
          rcases mem_prefix_of_seenPrefix cyc m (cyc m) hs with ⟨i, hi, heq⟩
          have hmi : m = i := hinj m i (Nat.lt_succ_self m) (Nat.lt_succ_of_lt hi) heq
          exact False.elim (Nat.ne_of_lt hi hmi.symm)
      have hstrict :
          countFinAux N (fun v => Q v && seenPrefix cyc m v) N + 1 <=
          countFinAux N (fun v => Q v && seenPrefix cyc (m + 1) v) N := by
        refine countFinAux_strict_lt
          (fun v => Q v && seenPrefix cyc m v)
          (fun v => Q v && seenPrefix cyc (m + 1) v)
          ?_ (cyc m) ?_ ?_ N (cyc m).2
        · intro v hv
          unfold seenPrefix
          cases hQ : Q v with
          | false =>
            rw [hQ] at hv
            exact Bool.noConfusion hv
          | true =>
            rw [hQ, Bool.true_and] at hv
            rw [Bool.true_and, hv]
            rfl
        · rw [hQm, hfresh]
          rfl
        · unfold seenPrefix
          rw [hQm, hfresh, nat_beq_refl (cyc m).1]
          rfl
      exact Nat.le_trans (Nat.add_le_add ih (Nat.le_refl 1)) hstrict

theorem countRange_comp_le_countFinAux {N : Nat} (Q : Fin N -> Bool)
    (cyc : Nat -> Fin N) (m : Nat)
    (hinj : ∀ i j : Nat, i < m -> j < m -> cyc i = cyc j -> i = j) :
    countRange (fun i => Q (cyc i)) m <= countFinAux N Q N := by
  have h1 := countRange_comp_le_countFinAux_seen Q cyc m hinj
  have h2 :
      countFinAux N (fun v => Q v && seenPrefix cyc m v) N <=
      countFinAux N Q N := by
    apply countFinAux_mono
    intro v hv
    cases hQv : Q v with
    | false =>
      rw [hQv] at hv
      exact Bool.noConfusion hv
    | true => rfl
  exact Nat.le_trans h1 h2

theorem cycle_deg_le_r_ceil_half_seeds_lower_bound {N : Nat} (r n : Nat)
    (G : SimpleGraph N) (S : Fin N -> Bool) (cyc : Nat -> Fin N)
    (seq : List (Option (Fin N)))
    (hn : 2 <= n)
    (hinj : ∀ i j : Nat, i < n -> j < n -> cyc i = cyc j -> i = j)
    (hS : ∀ i : Nat, i < n -> S (cyc i) = true)
    (hdeg : ∀ i : Nat, i < n -> vertexDeg G (cyc i) <= r)
    (hadj : ∀ i : Nat, i < n ->
      G.adj (cyc i) (cyc ((i + 1) % n)) = true ∧ G.adj (cyc ((i + 1) % n)) (cyc i) = true)
    (hburn : ∀ i : Nat, i < n -> runRoundsR r G seq (cyc i) = true) :
    n <= 2 * countSeeds S seq ∧ (n + 1) / 2 <= countSeeds S seq := by
  have hn1 : 1 <= n := le_one_of_le_two hn
  let A : Nat -> Bool := fun i => S (cyc i) && seededIn seq (cyc i)
  have hor : ∀ i : Nat, i < n -> (A i || A ((i + 1) % n)) = true := by
    intro i hi
    have hi_next : (i + 1) % n < n := Nat.mod_lt _ hn1
    have hpair := hadj i hi
    have hbi : (runRoundsR r G seq (cyc i) || runRoundsR r G seq (cyc ((i + 1) % n))) = true := by
      rw [hburn i hi]
      rfl
    rcases adj_deg_le_r_must_seed_one r G (cyc i) (cyc ((i + 1) % n)) seq
      hpair.1 hpair.2 (hdeg i hi) (hdeg _ hi_next) hbi with ⟨src, hmem, hseed⟩
    dsimp [A]
    rw [hS i hi, hS _ hi_next, Bool.true_and, Bool.true_and]
    cases hseed with
    | inl h1 =>
      rw [seededIn_of_mem _ seq src hmem h1]
      rfl
    | inr h2 =>
      rw [seededIn_of_mem _ seq src hmem h2]
      cases seededIn seq (cyc i) <;> rfl
  have hcyc := countRange_no_adj_false_cycle A n hn1 hor
  have hinj_le : countRange A n <= countFinAux N (fun v => S v && seededIn seq v) N :=
    countRange_comp_le_countFinAux (fun v => S v && seededIn seq v) cyc n hinj
  have hseeds_le : countFinAux N (fun v => S v && seededIn seq v) N <= countSeeds S seq :=
    countFinAux_seededIn_le_countSeeds S seq
  have htot : countRange A n <= countSeeds S seq := Nat.le_trans hinj_le hseeds_le
  omega

/-! ### Section 4 (Part D): `closedHelmGraph n`, `genClosedHelmGraph m n` & Exact `countFinAux` Bridges -/

def cycAdj (n i j : Nat) : Bool :=
  decide ((i + 1) % n = j % n) || decide ((j + 1) % n = i % n)

def leftIdx (n i : Nat) : Nat := (i + n - 1) % n
def rightIdx (n i : Nat) : Nat := (i + 1) % n

def b2Count3 (a b c : Bool) : Nat :=
  (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)

def b2Count4 (a b c d : Bool) : Nat :=
  (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0)

def closedHelmGraph (n : Nat) : SimpleGraph (2 * n + 1) where
  adj u v :=
    if u.1 == v.1 then false
    else if u.1 == 0 then (decide (1 <= v.1) && decide (v.1 <= n))
    else if v.1 == 0 then (decide (1 <= u.1) && decide (u.1 <= n))
    else if (decide (u.1 <= n) && decide (v.1 <= n)) then cycAdj n (u.1 - 1) (v.1 - 1)
    else if (decide (u.1 <= n) && decide (n < v.1)) then (v.1 == u.1 + n)
    else if (decide (n < u.1) && decide (v.1 <= n)) then (u.1 == v.1 + n)
    else cycAdj n (u.1 - (n + 1)) (v.1 - (n + 1))

def layerIdx (n idx : Nat) : Nat := (idx - 1) / n
def sectorIdx (n idx : Nat) : Nat := (idx - 1) % n

def genClosedHelmGraph (m n : Nat) : SimpleGraph (m * n + 1) where
  adj u v :=
    if u.1 == v.1 then false
    else if u.1 == 0 then (decide (1 <= m) && decide (1 <= v.1) && decide (v.1 <= n))
    else if v.1 == 0 then (decide (1 <= m) && decide (1 <= u.1) && decide (u.1 <= n))
    else
      (decide (layerIdx n u.1 = layerIdx n v.1) &&
        cycAdj n (sectorIdx n u.1) (sectorIdx n v.1)) ||
      (v.1 == u.1 + n) ||
      (u.1 == v.1 + n)

theorem genClosedHelmGraph_loopless (m n : Nat) (v : Fin (m * n + 1)) :
    (genClosedHelmGraph m n).adj v v = false := by
  unfold genClosedHelmGraph
  dsimp
  rw [nat_beq_refl v.1]
  rfl

theorem cycAdj_symm (n i j : Nat) : cycAdj n i j = cycAdj n j i := by
  unfold cycAdj
  cases decide ((i + 1) % n = j % n) <;> cases decide ((j + 1) % n = i % n) <;> rfl

theorem bool_or_right_comm3 (a b c : Bool) : (a || b || c) = (a || c || b) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem genClosedHelmGraph_symm (m n : Nat) (u v : Fin (m * n + 1)) :
    (genClosedHelmGraph m n).adj u v = (genClosedHelmGraph m n).adj v u := by
  unfold genClosedHelmGraph
  dsimp
  cases huv : (u.1 == v.1) with
  | true =>
    have heq : u.1 = v.1 := nat_eq_of_beq huv
    rw [heq, nat_beq_refl v.1]
  | false =>
    have hvu : (v.1 == u.1) = false :=
      nat_beq_eq_false_of_ne (Ne.symm (nat_ne_of_beq_eq_false huv))
    rw [hvu]
    cases hu0 : (u.1 == 0) with
    | true =>
      have hv0 : (v.1 == 0) = false := by
        have hueq : u.1 = 0 := nat_eq_of_beq hu0
        rw [hueq] at hvu
        exact hvu
      rw [hv0]
      rfl
    | false =>
      cases hv0 : (v.1 == 0) with
      | true => rfl
      | false =>
        dsimp
        have hlay : decide (layerIdx n u.1 = layerIdx n v.1) =
                    decide (layerIdx n v.1 = layerIdx n u.1) := by
          cases h1 : decide (layerIdx n u.1 = layerIdx n v.1) with
          | true => exact (decide_eq_true (of_decide_eq_true h1).symm).symm
          | false =>
            exact (decide_eq_false (fun hsym => of_decide_eq_false h1 hsym.symm)).symm
        rw [hlay, cycAdj_symm n (sectorIdx n u.1) (sectorIdx n v.1)]
        exact bool_or_right_comm3 _ _ _

theorem mul_add_div_mod_exact (n : Nat) (hn : 0 < n) :
    ∀ (k i : Nat), i < n -> (k * n + i) / n = k ∧ (k * n + i) % n = i
  | 0, i, hi => by
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi⟩
  | k + 1, i, hi => by
    have ih := mul_add_div_mod_exact n hn k i hi
    have hrew : (k + 1) * n + i = (k * n + i) + n := by
      rw [Nat.succ_mul]
      omega
    rw [hrew, Nat.add_div_right (k * n + i) hn, Nat.add_mod_right (k * n + i) n, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem genClosedHelmGraph_two_adj_eq (n : Nat) (hn : 1 <= n) (u v : Fin (2 * n + 1)) :
    (genClosedHelmGraph 2 n).adj u v = (closedHelmGraph n).adj u v := by
  unfold genClosedHelmGraph closedHelmGraph
  dsimp
  cases huv : (u.1 == v.1) with
  | true => rfl
  | false =>
    have hne : u.1 ≠ v.1 := nat_ne_of_beq_eq_false huv
    cases hu0 : (u.1 == 0) with
    | true => rfl
    | false =>
      have hu_pos : 1 <= u.1 := by
        have h0 := nat_ne_of_beq_eq_false hu0
        omega
      cases hv0 : (v.1 == 0) with
      | true => rfl
      | false =>
        have hv_pos : 1 <= v.1 := by
          have h0 := nat_ne_of_beq_eq_false hv0
          omega
        dsimp
        have hu_bound : u.1 <= 2 * n := by have := u.2; omega
        have hv_bound : v.1 <= 2 * n := by have := v.2; omega
        cases hu_in : decide (u.1 <= n) with
        | true =>
          have hun : u.1 <= n := of_decide_eq_true hu_in
          have hu_div := mul_add_div_mod_exact n hn 0 (u.1 - 1) (by omega)
          rw [Nat.zero_mul, Nat.zero_add] at hu_div
          have hlay_u : layerIdx n u.1 = 0 := hu_div.1
          have hsec_u : sectorIdx n u.1 = u.1 - 1 := hu_div.2
          cases hv_in : decide (v.1 <= n) with
          | true =>
            have hvn : v.1 <= n := of_decide_eq_true hv_in
            have hv_div := mul_add_div_mod_exact n hn 0 (v.1 - 1) (by omega)
            rw [Nat.zero_mul, Nat.zero_add] at hv_div
            have hlay_v : layerIdx n v.1 = 0 := hv_div.1
            have hsec_v : sectorIdx n v.1 = v.1 - 1 := hv_div.2
            rw [hlay_u, hlay_v, hsec_u, hsec_v]
            have hsp1 : (v.1 == u.1 + n) = false := nat_beq_eq_false_of_ne (by omega)
            have hsp2 : (u.1 == v.1 + n) = false := nat_beq_eq_false_of_ne (by omega)
            rw [hsp1, hsp2]
            cases cycAdj n (u.1 - 1) (v.1 - 1) <;> rfl
          | false =>
            have hv_gt : n < v.1 := by have := of_decide_eq_false hv_in; omega
            have hv_out : decide (n < v.1) = true := decide_eq_true hv_gt
            rw [hv_out]
            dsimp
            have hrew_v : v.1 - 1 = 1 * n + (v.1 - (n + 1)) := by omega
            have hv_div := mul_add_div_mod_exact n hn 1 (v.1 - (n + 1)) (by omega)
            have hlay_v : layerIdx n v.1 = 1 := by
              unfold layerIdx; rw [hrew_v]; exact hv_div.1
            rw [hlay_u, hlay_v]
            have hsp2 : (u.1 == v.1 + n) = false := nat_beq_eq_false_of_ne (by omega)
            rw [hsp2]
            cases (v.1 == u.1 + n) <;> rfl
        | false =>
          have hu_gt : n < u.1 := by have := of_decide_eq_false hu_in; omega
          have hu_out : decide (n < u.1) = true := decide_eq_true hu_gt
          rw [hu_out]
          have hrew_u : u.1 - 1 = 1 * n + (u.1 - (n + 1)) := by omega
          have hu_div := mul_add_div_mod_exact n hn 1 (u.1 - (n + 1)) (by omega)
          have hlay_u : layerIdx n u.1 = 1 := by
            unfold layerIdx; rw [hrew_u]; exact hu_div.1
          have hsec_u : sectorIdx n u.1 = u.1 - (n + 1) := by
            unfold sectorIdx; rw [hrew_u]; exact hu_div.2
          cases hv_in : decide (v.1 <= n) with
          | true =>
            have hvn : v.1 <= n := of_decide_eq_true hv_in
            dsimp
            have hv_div := mul_add_div_mod_exact n hn 0 (v.1 - 1) (by omega)
            rw [Nat.zero_mul, Nat.zero_add] at hv_div
            have hlay_v : layerIdx n v.1 = 0 := hv_div.1
            rw [hlay_u, hlay_v]
            have hsp1 : (v.1 == u.1 + n) = false := nat_beq_eq_false_of_ne (by omega)
            rw [hsp1]
            cases (u.1 == v.1 + n) <;> rfl
          | false =>
            have hv_gt : n < v.1 := by have := of_decide_eq_false hv_in; omega
            dsimp
            have hrew_v : v.1 - 1 = 1 * n + (v.1 - (n + 1)) := by omega
            have hv_div := mul_add_div_mod_exact n hn 1 (v.1 - (n + 1)) (by omega)
            have hlay_v : layerIdx n v.1 = 1 := by
              unfold layerIdx; rw [hrew_v]; exact hv_div.1
            have hsec_v : sectorIdx n v.1 = v.1 - (n + 1) := by
              unfold sectorIdx; rw [hrew_v]; exact hv_div.2
            rw [hlay_u, hlay_v, hsec_u, hsec_v]
            have hsp1 : (v.1 == u.1 + n) = false := nat_beq_eq_false_of_ne (by omega)
            have hsp2 : (u.1 == v.1 + n) = false := nat_beq_eq_false_of_ne (by omega)
            rw [hsp1, hsp2]
            cases cycAdj n (u.1 - (n + 1)) (v.1 - (n + 1)) <;> rfl

/-! ### Finite-Support `countFinAux` Evaluators (`countFinAux_ind_single`, 3-Point & 4-Point) -/

theorem countFinAux_ind_aux {N : Nat} (a : Fin N) (B : Fin N -> Bool) :
    ∀ i : Nat,
      countFinAux N (fun u => (u.1 == a.1) && B u) i =
      (if a.1 < i then (if B a then 1 else 0) else 0)
  | 0 => rfl
  | i + 1 => by
    unfold countFinAux
    rw [countFinAux_ind_aux a B i]
    cases hbeq : (i == a.1) with
    | true =>
      have heq : i = a.1 := nat_eq_of_beq hbeq
      have hnot_lt : ¬ (a.1 < i) := by omega
      have hlt_succ : a.1 < i + 1 := by omega
      simp only [hnot_lt, hlt_succ, ↓reduceIte]
      rw [Nat.zero_add]
      cases Nat.decLt i N with
      | isFalse hnot => exact False.elim (hnot (heq ▸ a.2))
      | isTrue hlt =>
        have hfin : (⟨i, hlt⟩ : Fin N) = a := Fin.ext heq
        have hBa : B ⟨i, hlt⟩ = B a := congrArg B hfin
        simp only [hlt, ↓reduceDIte, hbeq, Bool.true_and, hBa]
    | false =>
      have hne : i ≠ a.1 := nat_ne_of_beq_eq_false hbeq
      have hzero : (if h : i < N then (if ((⟨i, h⟩ : Fin N).1 == a.1) && B ⟨i, h⟩ then 1 else 0) else 0) = 0 := by
        cases Nat.decLt i N with
        | isFalse hnot => simp only [hnot, ↓reduceDIte]
        | isTrue hlt =>
          simp only [hlt, ↓reduceDIte, hbeq, Bool.false_and]
          rfl
      rw [hzero, Nat.add_zero]
      cases Nat.decLt a.1 i with
      | isTrue hlt =>
        have hlt2 : a.1 < i + 1 := Nat.lt_succ_of_lt hlt
        simp only [hlt, hlt2, ↓reduceIte]
      | isFalse hnot =>
        have hnot2 : ¬ (a.1 < i + 1) := by omega
        simp only [hnot, hnot2, ↓reduceIte]

theorem countFinAux_ind_single {N : Nat} (a : Fin N) (B : Fin N -> Bool) :
    countFinAux N (fun u => (u.1 == a.1) && B u) N = (if B a then 1 else 0) := by
  rw [countFinAux_ind_aux a B N]
  have ha : a.1 < N := a.2
  simp only [ha, ↓reduceIte]

theorem countFinAux_or_disjoint {N : Nat} (P Q : Fin N -> Bool)
    (hdisj : ∀ u : Fin N, P u = true -> Q u = true -> False) :
    ∀ i : Nat, countFinAux N (fun u => P u || Q u) i = countFinAux N P i + countFinAux N Q i
  | 0 => rfl
  | i + 1 => by
    unfold countFinAux
    rw [countFinAux_or_disjoint P Q hdisj i]
    cases Nat.decLt i N with
    | isFalse hnot =>
      simp only [hnot, ↓reduceDIte, Nat.add_zero]
    | isTrue hlt =>
      simp only [hlt, ↓reduceDIte]
      rw [bool_if_or_disjoint (hdisj ⟨i, hlt⟩)]
      omega

theorem vertexDeg_eq_blueNeighbors_true {N : Nat} (G : SimpleGraph N) (v : Fin N) :
    vertexDeg G v = blueNeighbors G (fun _ => true) v := by
  unfold vertexDeg blueNeighbors
  apply countFinAux_congr
  intro u
  cases G.adj v u <;> rfl

theorem blueNeighbors_eq_b2Count3_of_adj {N : Nat} (G : SimpleGraph N) (B : Fin N -> Bool)
    (v a b c : Fin N)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1)
    (hadj : ∀ u : Fin N, G.adj v u = ((u.1 == a.1) || (u.1 == b.1) || (u.1 == c.1))) :
    blueNeighbors G B v = b2Count3 (B a) (B b) (B c) := by
  unfold blueNeighbors
  let Pa : Fin N -> Bool := fun u => (u.1 == a.1) && B u
  let Pb : Fin N -> Bool := fun u => (u.1 == b.1) && B u
  let Pc : Fin N -> Bool := fun u => (u.1 == c.1) && B u
  have hcongr :
      countFinAux N (fun u => G.adj v u && B u) N =
      countFinAux N (fun u => (Pa u || Pb u) || Pc u) N := by
    apply countFinAux_congr
    intro u
    rw [hadj u, bool_or_and_distrib_right, bool_or_and_distrib_right]
  rw [hcongr]
  have hd_abc : ∀ u : Fin N, (Pa u || Pb u) = true -> Pc u = true -> False := by
    intro u hab_u hc_u
    dsimp [Pc] at hc_u
    cases huc : (u.1 == c.1) with
    | false => rw [huc] at hc_u; exact Bool.noConfusion hc_u
    | true =>
      have huc_eq : u.1 = c.1 := nat_eq_of_beq huc
      dsimp [Pa, Pb] at hab_u
      rw [huc_eq, nat_beq_eq_false_of_ne (Ne.symm hac),
          nat_beq_eq_false_of_ne (Ne.symm hbc)] at hab_u
      exact Bool.noConfusion hab_u
  have hd_ab : ∀ u : Fin N, Pa u = true -> Pb u = true -> False := by
    intro u ha_u hb_u
    dsimp [Pa, Pb] at ha_u hb_u
    cases hua : (u.1 == a.1) with
    | false => rw [hua] at ha_u; exact Bool.noConfusion ha_u
    | true =>
      have hua_eq : u.1 = a.1 := nat_eq_of_beq hua
      rw [hua_eq, nat_beq_eq_false_of_ne hab] at hb_u
      exact Bool.noConfusion hb_u
  rw [countFinAux_or_disjoint _ _ hd_abc N,
      countFinAux_or_disjoint _ _ hd_ab N,
      countFinAux_ind_single a B,
      countFinAux_ind_single b B,
      countFinAux_ind_single c B]
  rfl

theorem blueNeighbors_eq_b2Count4_of_adj {N : Nat} (G : SimpleGraph N) (B : Fin N -> Bool)
    (v a b c d : Fin N)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1)
    (hadj : ∀ u : Fin N, G.adj v u = ((u.1 == a.1) || (u.1 == b.1) || (u.1 == c.1) || (u.1 == d.1))) :
    blueNeighbors G B v = b2Count4 (B a) (B b) (B c) (B d) := by
  unfold blueNeighbors
  let Pa : Fin N -> Bool := fun u => (u.1 == a.1) && B u
  let Pb : Fin N -> Bool := fun u => (u.1 == b.1) && B u
  let Pc : Fin N -> Bool := fun u => (u.1 == c.1) && B u
  let Pd : Fin N -> Bool := fun u => (u.1 == d.1) && B u
  have hcongr :
      countFinAux N (fun u => G.adj v u && B u) N =
      countFinAux N (fun u => ((Pa u || Pb u) || Pc u) || Pd u) N := by
    apply countFinAux_congr
    intro u
    rw [hadj u, bool_or_and_distrib_right, bool_or_and_distrib_right, bool_or_and_distrib_right]
  rw [hcongr]
  have hd4 : ∀ u : Fin N, ((Pa u || Pb u) || Pc u) = true -> Pd u = true -> False := by
    intro u h123 h4
    dsimp [Pd] at h4
    cases hud : (u.1 == d.1) with
    | false => rw [hud] at h4; exact Bool.noConfusion h4
    | true =>
      have heq : u.1 = d.1 := nat_eq_of_beq hud
      dsimp [Pa, Pb, Pc] at h123
      rw [heq, nat_beq_eq_false_of_ne (Ne.symm had),
          nat_beq_eq_false_of_ne (Ne.symm hbd),
          nat_beq_eq_false_of_ne (Ne.symm hcd)] at h123
      exact Bool.noConfusion h123
  have hd3 : ∀ u : Fin N, (Pa u || Pb u) = true -> Pc u = true -> False := by
    intro u h12 h3
    dsimp [Pc] at h3
    cases huc : (u.1 == c.1) with
    | false => rw [huc] at h3; exact Bool.noConfusion h3
    | true =>
      have heq : u.1 = c.1 := nat_eq_of_beq huc
      dsimp [Pa, Pb] at h12
      rw [heq, nat_beq_eq_false_of_ne (Ne.symm hac),
          nat_beq_eq_false_of_ne (Ne.symm hbc)] at h12
      exact Bool.noConfusion h12
  have hd2 : ∀ u : Fin N, Pa u = true -> Pb u = true -> False := by
    intro u h1 h2
    dsimp [Pa, Pb] at h1 h2
    cases hua : (u.1 == a.1) with
    | false => rw [hua] at h1; exact Bool.noConfusion h1
    | true =>
      have heq : u.1 = a.1 := nat_eq_of_beq hua
      rw [heq, nat_beq_eq_false_of_ne hab] at h2
      exact Bool.noConfusion h2
  rw [countFinAux_or_disjoint _ _ hd4 N,
      countFinAux_or_disjoint _ _ hd3 N,
      countFinAux_or_disjoint _ _ hd2 N,
      countFinAux_ind_single a B,
      countFinAux_ind_single b B,
      countFinAux_ind_single c B,
      countFinAux_ind_single d B]
  rfl

/-! ### Modular Cycle Index Lemmas (`3 <= n`) -/

theorem leftIdx_lt (n i : Nat) (hn : 1 <= n) : leftIdx n i < n :=
  Nat.mod_lt _ hn

theorem rightIdx_lt (n i : Nat) (hn : 1 <= n) : rightIdx n i < n :=
  Nat.mod_lt _ hn

theorem leftIdx_val (n i : Nat) (hn : 2 <= n) (hi : i < n) :
    leftIdx n i = (if i = 0 then n - 1 else i - 1) := by
  unfold leftIdx
  cases i with
  | zero =>
    simp only [↓reduceIte, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  | succ i0 =>
    have hne : i0 + 1 ≠ 0 := Nat.succ_ne_zero i0
    simp only [hne, ↓reduceIte]
    have hrew : i0 + 1 + n - 1 = i0 + n := by omega
    rw [hrew, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hi)

theorem rightIdx_val (n i : Nat) (hi : i < n) :
    rightIdx n i = (if i + 1 = n then 0 else i + 1) := by
  unfold rightIdx
  cases h : decide (i + 1 = n) with
  | true =>
    have heq : i + 1 = n := of_decide_eq_true h
    simp only [heq, ↓reduceIte, Nat.mod_self]
  | false =>
    have hne : i + 1 ≠ n := of_decide_eq_false h
    simp only [hne, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)

theorem left_right_self_distinct (n i : Nat) (hn : 3 <= n) (hi : i < n) :
    leftIdx n i ≠ i ∧ rightIdx n i ≠ i ∧ leftIdx n i ≠ rightIdx n i := by
  rw [leftIdx_val n i (le_two_of_le_three hn) hi, rightIdx_val n i hi]
  cases hi0 : decide (i = 0) with
  | true =>
    have h0 : i = 0 := of_decide_eq_true hi0
    subst h0
    have hnot : ¬ (0 + 1 = n) := by omega
    simp only [hnot, ↓reduceIte]
    omega
  | false =>
    have hne0 : i ≠ 0 := of_decide_eq_false hi0
    simp only [hne0, ↓reduceIte]
    cases hlast : decide (i + 1 = n) with
    | true =>
      have hl : i + 1 = n := of_decide_eq_true hlast
      simp only [hl, ↓reduceIte]
      omega
    | false =>
      have hnl : i + 1 ≠ n := of_decide_eq_false hlast
      simp only [hnl, ↓reduceIte]
      omega

theorem cycAdj_eq_left_or_right (n i j : Nat) (hn : 3 <= n) (hi : i < n) (hj : j < n) :
    cycAdj n i j = ((j == leftIdx n i) || (j == rightIdx n i)) := by
  unfold cycAdj
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
  have hd1 : decide ((i + 1) % n = j) = (j == rightIdx n i) := by
    unfold rightIdx
    cases hbeq : (j == (i + 1) % n) with
    | true =>
      rw [nat_eq_of_beq hbeq]
      exact decide_eq_true rfl
    | false =>
      have hne := nat_ne_of_beq_eq_false hbeq
      exact decide_eq_false (Ne.symm hne)
  have hd2 : decide ((j + 1) % n = i) = (j == leftIdx n i) := by
    change decide (rightIdx n j = i) = (j == leftIdx n i)
    rw [rightIdx_val n j hj, leftIdx_val n i (le_two_of_le_three hn) hi]
    cases hi0 : decide (i = 0) with
    | true =>
      have h0 : i = 0 := of_decide_eq_true hi0
      subst h0
      simp only [↓reduceIte]
      cases hjlast : decide (j + 1 = n) with
      | true =>
        have hjl : j + 1 = n := of_decide_eq_true hjlast
        simp only [hjl, ↓reduceIte]
        have hjeq : j = n - 1 := by omega
        rw [hjeq, nat_beq_refl]
        rfl
      | false =>
        have hjnl : j + 1 ≠ n := of_decide_eq_false hjlast
        simp only [hjnl, ↓reduceIte]
        rw [decide_eq_false (by omega), nat_beq_eq_false_of_ne (by omega)]
    | false =>
      have hne0 : i ≠ 0 := of_decide_eq_false hi0
      simp only [hne0, ↓reduceIte]
      cases hjlast : decide (j + 1 = n) with
      | true =>
        have hjl : j + 1 = n := of_decide_eq_true hjlast
        simp only [hjl, ↓reduceIte]
        rw [decide_eq_false (Ne.symm hne0), nat_beq_eq_false_of_ne (by omega)]
      | false =>
        have hjnl : j + 1 ≠ n := of_decide_eq_false hjlast
        simp only [hjnl, ↓reduceIte]
        cases hbeq : (j == i - 1) with
        | true =>
          have hjeq : j = i - 1 := nat_eq_of_beq hbeq
          exact decide_eq_true (by omega)
        | false =>
          have hjne : j ≠ i - 1 := nat_ne_of_beq_eq_false hbeq
          exact decide_eq_false (by omega)
  unfold rightIdx at hd1 ⊢
  rw [hd1, hd2]
  cases (j == leftIdx n i) <;> cases (j == (i + 1) % n) <;> rfl

/-! ### Exact `CH_n` (`closedHelmGraph n`) `countFinAux` Neighborhood & Degree Bridges -/

def hubVert (n : Nat) : Fin (2 * n + 1) := ⟨0, Nat.zero_lt_succ (2 * n)⟩

def innerVert (n i : Nat) (hi : i < n) : Fin (2 * n + 1) :=
  ⟨i + 1, by omega⟩

def outerVert (n i : Nat) (hi : i < n) : Fin (2 * n + 1) :=
  ⟨n + 1 + i, by omega⟩

def innerProfile (n : Nat) (B : Fin (2 * n + 1) -> Bool) (i : Nat) : Bool :=
  if h : i < n then B (innerVert n i h) else false

def outerProfile (n : Nat) (B : Fin (2 * n + 1) -> Bool) (i : Nat) : Bool :=
  if h : i < n then B (outerVert n i h) else false

theorem closedHelm_hub_prefix_eq (n : Nat) (B : Fin (2 * n + 1) -> Bool) :
    ∀ k : Nat, k <= n ->
      countFinAux (2 * n + 1)
        (fun u => (closedHelmGraph n).adj (hubVert n) u && B u) (k + 1) =
      countRange (innerProfile n B) k
  | 0, _ => by
    unfold countFinAux countRange
    have h0 : 0 < 2 * n + 1 := Nat.zero_lt_succ (2 * n)
    simp only [h0, ↓reduceDIte]
    unfold closedHelmGraph hubVert
    rfl
  | k + 1, hkn => by
    rw [countFinAux_succ (2 * n + 1) _ (k + 1),
        closedHelm_hub_prefix_eq n B k (Nat.le_of_succ_le hkn),
        countRange_succ (innerProfile n B) k]
    have hlt : k + 1 < 2 * n + 1 := by omega
    simp only [hlt, ↓reduceDIte]
    have hadj_true : (closedHelmGraph n).adj (hubVert n) ⟨k + 1, hlt⟩ = true := by
      unfold closedHelmGraph hubVert
      dsimp
      rw [decide_eq_true (Nat.succ_le_succ (Nat.zero_le k)), decide_eq_true hkn]
      rfl
    rw [hadj_true, Bool.true_and]
    unfold innerProfile innerVert
    have hkn_lt : k < n := hkn
    simp only [hkn_lt, ↓reduceDIte]

theorem closedHelm_hub_tail_const (n : Nat) (B : Fin (2 * n + 1) -> Bool) :
    ∀ m : Nat, n + 1 <= m ->
      countFinAux (2 * n + 1)
        (fun u => (closedHelmGraph n).adj (hubVert n) u && B u) m =
      countFinAux (2 * n + 1)
        (fun u => (closedHelmGraph n).adj (hubVert n) u && B u) (n + 1)
  | 0, h => by omega
  | j + 1, h => by
    cases heq : decide (j = n) with
    | true =>
      have hjn : j = n := of_decide_eq_true heq
      rw [hjn]
    | false =>
      have hjne : j ≠ n := of_decide_eq_false heq
      have hnj : n + 1 <= j := by omega
      rw [countFinAux_succ (2 * n + 1) _ j,
          closedHelm_hub_tail_const n B j hnj]
      cases Nat.decLt j (2 * n + 1) with
      | isFalse hnot =>
        simp only [hnot, ↓reduceDIte, Nat.add_zero]
      | isTrue hlt =>
        simp only [hlt, ↓reduceDIte]
        have hadj_false : (closedHelmGraph n).adj (hubVert n) ⟨j, hlt⟩ = false := by
          unfold closedHelmGraph hubVert
          dsimp
          have hnot_le : decide (j <= n) = false := decide_eq_false (by omega)
          rw [hnot_le, Bool.and_false]
          have h0j : (0 == j) = false := nat_beq_eq_false_of_ne (by omega)
          simp only [h0j]
          rfl
        rw [hadj_false, Bool.false_and]
        rfl

theorem closedHelm_hub_blueNeighbors_eq (n : Nat) (B : Fin (2 * n + 1) -> Bool) :
    blueNeighbors (closedHelmGraph n) B (hubVert n) = countRange (innerProfile n B) n := by
  unfold blueNeighbors
  rw [closedHelm_hub_tail_const n B (2 * n + 1) (by omega),
      closedHelm_hub_prefix_eq n B n (Nat.le_refl n)]

theorem closedHelm_hub_deg_eq_n (n : Nat) :
    vertexDeg (closedHelmGraph n) (hubVert n) = n := by
  rw [vertexDeg_eq_blueNeighbors_true, closedHelm_hub_blueNeighbors_eq]
  apply countRange_const_true
  intro i hi
  unfold innerProfile
  simp only [hi, ↓reduceDIte]

theorem closedHelm_outer_adj_char (n i : Nat) (hn : 3 <= n) (hi : i < n)
    (u : Fin (2 * n + 1)) :
    (closedHelmGraph n).adj (outerVert n i hi) u =
    ((u.1 == (innerVert n i hi).1) ||
     (u.1 == (outerVert n (leftIdx n i) (leftIdx_lt n i (le_one_of_le_three hn))).1) ||
     (u.1 == (outerVert n (rightIdx n i) (rightIdx_lt n i (le_one_of_le_three hn))).1)) := by
  have hn1 : 1 <= n := le_one_of_le_three hn
  unfold closedHelmGraph outerVert innerVert
  dsimp
  have hdist := left_right_self_distinct n i hn hi
  have hl_lt : leftIdx n i < n := leftIdx_lt n i hn1
  have hr_lt : rightIdx n i < n := rightIdx_lt n i hn1
  cases huv : (n + 1 + i == u.1) with
  | true =>
    have heq : u.1 = n + 1 + i := (nat_eq_of_beq huv).symm
    have h1 : (u.1 == i + 1) = false := nat_beq_eq_false_of_ne (by omega)
    have h2 : (u.1 == n + 1 + leftIdx n i) = false := nat_beq_eq_false_of_ne (by omega)
    have h3 : (u.1 == n + 1 + rightIdx n i) = false := nat_beq_eq_false_of_ne (by omega)
    rw [h1, h2, h3]
    rfl
  | false =>
    have hv0 : (n + 1 + i == 0) = false := nat_beq_eq_false_of_ne (by omega)
    rw [hv0]
    cases hu0 : (u.1 == 0) with
    | true =>
      have hu_eq0 : u.1 = 0 := nat_eq_of_beq hu0
      have hd_le : decide (n + 1 + i <= n) = false := decide_eq_false (by omega)
      have h1 : (u.1 == i + 1) = false := nat_beq_eq_false_of_ne (by omega)
      have h2 : (u.1 == n + 1 + leftIdx n i) = false := nat_beq_eq_false_of_ne (by omega)
      have h3 : (u.1 == n + 1 + rightIdx n i) = false := nat_beq_eq_false_of_ne (by omega)
      rw [hd_le, h1, h2, h3, Bool.and_false]
      rfl
    | false =>
      have hu_pos : 1 <= u.1 := by have := nat_ne_of_beq_eq_false hu0; omega
      have hv_not_le : decide (n + 1 + i <= n) = false := decide_eq_false (by omega)
      have hv_gt : decide (n < n + 1 + i) = true := decide_eq_true (by omega)
      rw [hv_not_le, hv_gt]
      dsimp
      cases hu_le : decide (u.1 <= n) with
      | true =>
        have hun : u.1 <= n := of_decide_eq_true hu_le
        dsimp
        have h2 : (u.1 == n + 1 + leftIdx n i) = false := nat_beq_eq_false_of_ne (by omega)
        have h3 : (u.1 == n + 1 + rightIdx n i) = false := nat_beq_eq_false_of_ne (by omega)
        have hsp : (n + 1 + i == u.1 + n) = (u.1 == i + 1) :=
          nat_beq_congr (by omega) (by omega)
        rw [h2, h3, hsp, Bool.or_false, Bool.or_false]
      | false =>
        have hu_gt : n < u.1 := by have := of_decide_eq_false hu_le; omega
        have hu_bound : u.1 <= 2 * n := by have := u.2; omega
        dsimp
        have hsub_i : n + 1 + i - (n + 1) = i := by omega
        have hj_lt : u.1 - (n + 1) < n := by omega
        have h1 : (u.1 == i + 1) = false := nat_beq_eq_false_of_ne (by omega)
        have hbL : (u.1 - (n + 1) == leftIdx n i) = (u.1 == n + 1 + leftIdx n i) :=
          nat_beq_congr (by omega) (by omega)
        have hbR : (u.1 - (n + 1) == rightIdx n i) = (u.1 == n + 1 + rightIdx n i) :=
          nat_beq_congr (by omega) (by omega)
        rw [hsub_i, cycAdj_eq_left_or_right n i (u.1 - (n + 1)) hn hi hj_lt,
            h1, hbL, hbR, Bool.false_or]

theorem closedHelm_outer_blueNeighbors_eq (n i : Nat) (hn : 3 <= n) (hi : i < n)
    (B : Fin (2 * n + 1) -> Bool) :
    blueNeighbors (closedHelmGraph n) B (outerVert n i hi) =
    b2Count3
      (B (innerVert n i hi))
      (B (outerVert n (leftIdx n i) (leftIdx_lt n i (le_one_of_le_three hn))))
      (B (outerVert n (rightIdx n i) (rightIdx_lt n i (le_one_of_le_three hn)))) := by
  have hdist := left_right_self_distinct n i hn hi
  apply blueNeighbors_eq_b2Count3_of_adj (closedHelmGraph n) B (outerVert n i hi)
    (innerVert n i hi)
    (outerVert n (leftIdx n i) (leftIdx_lt n i (le_one_of_le_three hn)))
    (outerVert n (rightIdx n i) (rightIdx_lt n i (le_one_of_le_three hn)))
  · unfold innerVert outerVert; dsimp; omega
  · unfold innerVert outerVert; dsimp; omega
  · unfold outerVert; dsimp; omega
  · exact closedHelm_outer_adj_char n i hn hi

theorem closedHelm_outer_deg_eq_three (n i : Nat) (hn : 3 <= n) (hi : i < n) :
    vertexDeg (closedHelmGraph n) (outerVert n i hi) = 3 := by
  rw [vertexDeg_eq_blueNeighbors_true, closedHelm_outer_blueNeighbors_eq n i hn hi]
  rfl

theorem closedHelm_inner_adj_char (n i : Nat) (hn : 3 <= n) (hi : i < n)
    (u : Fin (2 * n + 1)) :
    (closedHelmGraph n).adj (innerVert n i hi) u =
    ((u.1 == (hubVert n).1) ||
     (u.1 == (outerVert n i hi).1) ||
     (u.1 == (innerVert n (leftIdx n i) (leftIdx_lt n i (le_one_of_le_three hn))).1) ||
     (u.1 == (innerVert n (rightIdx n i) (rightIdx_lt n i (le_one_of_le_three hn))).1)) := by
  have hn1 : 1 <= n := le_one_of_le_three hn
  unfold closedHelmGraph hubVert innerVert outerVert
  dsimp
  have hdist := left_right_self_distinct n i hn hi
  have hl_lt : leftIdx n i < n := leftIdx_lt n i hn1
  have hr_lt : rightIdx n i < n := rightIdx_lt n i hn1
  cases huv : (i + 1 == u.1) with
  | true =>
    have heq : u.1 = i + 1 := (nat_eq_of_beq huv).symm
    have h0 : (u.1 == 0) = false := nat_beq_eq_false_of_ne (by omega)
    have h1 : (u.1 == n + 1 + i) = false := nat_beq_eq_false_of_ne (by omega)
    have h2 : (u.1 == leftIdx n i + 1) = false := nat_beq_eq_false_of_ne (by omega)
    have h3 : (u.1 == rightIdx n i + 1) = false := nat_beq_eq_false_of_ne (by omega)
    rw [h0, h1, h2, h3]
    rfl
  | false =>
    cases hu0 : (u.1 == 0) with
    | true =>
      rw [decide_eq_true (Nat.succ_le_succ (Nat.zero_le i)), decide_eq_true (Nat.succ_le_of_lt hi)]
      rfl
    | false =>
      have hu_pos : 1 <= u.1 := by have := nat_ne_of_beq_eq_false hu0; omega
      have hv_le : decide (i + 1 <= n) = true := decide_eq_true (Nat.succ_le_of_lt hi)
      rw [hv_le]
      dsimp
      cases hu_le : decide (u.1 <= n) with
      | true =>
        have hun : u.1 <= n := of_decide_eq_true hu_le
        dsimp
        have hj_lt : u.1 - 1 < n := by omega
        have h1 : (u.1 == n + 1 + i) = false := nat_beq_eq_false_of_ne (by omega)
        have hbL : (u.1 - 1 == leftIdx n i) = (u.1 == leftIdx n i + 1) :=
          nat_beq_congr (by omega) (by omega)
        have hbR : (u.1 - 1 == rightIdx n i) = (u.1 == rightIdx n i + 1) :=
          nat_beq_congr (by omega) (by omega)
        rw [cycAdj_eq_left_or_right n i (u.1 - 1) hn hi hj_lt,
            h1, hbL, hbR, Bool.false_or, Bool.false_or]
      | false =>
        have hu_gt : n < u.1 := by have := of_decide_eq_false hu_le; omega
        have hu_gt_dec : decide (n < u.1) = true := decide_eq_true hu_gt
        rw [hu_gt_dec]
        dsimp
        have h2 : (u.1 == leftIdx n i + 1) = false := nat_beq_eq_false_of_ne (by omega)
        have h3 : (u.1 == rightIdx n i + 1) = false := nat_beq_eq_false_of_ne (by omega)
        have hcomm : i + 1 + n = n + 1 + i := by omega
        rw [h2, h3, hcomm, Bool.false_or, Bool.or_false, Bool.or_false]

theorem closedHelm_inner_blueNeighbors_eq (n i : Nat) (hn : 3 <= n) (hi : i < n)
    (B : Fin (2 * n + 1) -> Bool) :
    blueNeighbors (closedHelmGraph n) B (innerVert n i hi) =
    b2Count4
      (B (hubVert n))
      (B (outerVert n i hi))
      (B (innerVert n (leftIdx n i) (leftIdx_lt n i (le_one_of_le_three hn))))
      (B (innerVert n (rightIdx n i) (rightIdx_lt n i (le_one_of_le_three hn)))) := by
  have hdist := left_right_self_distinct n i hn hi
  have hl_lt : leftIdx n i < n := leftIdx_lt n i (le_one_of_le_three hn)
  have hr_lt : rightIdx n i < n := rightIdx_lt n i (le_one_of_le_three hn)
  apply blueNeighbors_eq_b2Count4_of_adj (closedHelmGraph n) B (innerVert n i hi)
    (hubVert n)
    (outerVert n i hi)
    (innerVert n (leftIdx n i) hl_lt)
    (innerVert n (rightIdx n i) hr_lt)
  · unfold hubVert outerVert; dsimp; omega
  · unfold hubVert innerVert; dsimp; omega
  · unfold hubVert innerVert; dsimp; omega
  · unfold outerVert innerVert; dsimp; omega
  · unfold outerVert innerVert; dsimp; omega
  · unfold innerVert; dsimp; omega
  · exact closedHelm_inner_adj_char n i hn hi

theorem closedHelm_inner_deg_eq_four (n i : Nat) (hn : 3 <= n) (hi : i < n) :
    vertexDeg (closedHelmGraph n) (innerVert n i hi) = 4 := by
  rw [vertexDeg_eq_blueNeighbors_true, closedHelm_inner_blueNeighbors_eq n i hn hi]
  rfl

theorem closedHelm_hub_roundStepR_eq (r n : Nat) (B : Fin (2 * n + 1) -> Bool)
    (src : Option (Fin (2 * n + 1))) :
    roundStepR r (closedHelmGraph n) B src (hubVert n) =
    (B (hubVert n) || decide (r <= countRange (innerProfile n B) n) ||
     srcPred src (hubVert n)) := by
  unfold roundStepR propStepR
  rw [closedHelm_hub_blueNeighbors_eq]

theorem closedHelm_inner_roundStepR_eq (r n i : Nat) (hn : 3 <= n) (hi : i < n)
    (B : Fin (2 * n + 1) -> Bool) (src : Option (Fin (2 * n + 1))) :
    roundStepR r (closedHelmGraph n) B src (innerVert n i hi) =
    (B (innerVert n i hi) ||
     decide (r <= b2Count4
       (B (hubVert n))
       (B (outerVert n i hi))
       (B (innerVert n (leftIdx n i) (leftIdx_lt n i (le_one_of_le_three hn))))
       (B (innerVert n (rightIdx n i) (rightIdx_lt n i (le_one_of_le_three hn))))) ||
     srcPred src (innerVert n i hi)) := by
  unfold roundStepR propStepR
  rw [closedHelm_inner_blueNeighbors_eq n i hn hi]

theorem closedHelm_outer_roundStepR_eq (r n i : Nat) (hn : 3 <= n) (hi : i < n)
    (B : Fin (2 * n + 1) -> Bool) (src : Option (Fin (2 * n + 1))) :
    roundStepR r (closedHelmGraph n) B src (outerVert n i hi) =
    (B (outerVert n i hi) ||
     decide (r <= b2Count3
       (B (innerVert n i hi))
       (B (outerVert n (leftIdx n i) (leftIdx_lt n i (le_one_of_le_three hn))))
       (B (outerVert n (rightIdx n i) (rightIdx_lt n i (le_one_of_le_three hn))))) ||
     srcPred src (outerVert n i hi)) := by
  unfold roundStepR propStepR
  rw [closedHelm_outer_blueNeighbors_eq n i hn hi]

/-! ### Generalized `CH_{m, n}` (`genClosedHelmGraph m n`) Outer-Layer `L_m` Bridges & Bounds -/

theorem pred_mul_add_lt (m n i : Nat) (hm : 1 <= m) (hi : i < n) :
    (m - 1) * n + 1 + i < m * n + 1 := by
  have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  have hmul : ((m - 1) + 1) * n = (m - 1) * n + n := Nat.succ_mul (m - 1) n
  rw [hm_eq] at hmul
  omega

theorem sub2_mul_add_lt (m n i : Nat) (hm : 2 <= m) (hi : i < n) :
    (m - 2) * n + 1 + i < m * n + 1 := by
  have hm1 : ((m - 2) + 1) * n = (m - 2) * n + n := Nat.succ_mul (m - 2) n
  have hm2 : (((m - 2) + 1) + 1) * n = ((m - 2) + 1) * n + n := Nat.succ_mul ((m - 2) + 1) n
  have heq : ((m - 2) + 1) + 1 = m := by omega
  rw [heq] at hm2
  omega

def genOuterVert (m n : Nat) (hm : 1 <= m) (i : Nat) (hi : i < n) : Fin (m * n + 1) :=
  ⟨(m - 1) * n + 1 + i, pred_mul_add_lt m n i hm hi⟩

def genPenultVert (m n : Nat) (hm : 2 <= m) (i : Nat) (hi : i < n) : Fin (m * n + 1) :=
  ⟨(m - 2) * n + 1 + i, sub2_mul_add_lt m n i hm hi⟩

def isOuterLayer (m n : Nat) (v : Fin (m * n + 1)) : Bool :=
  decide ((m - 1) * n + 1 <= v.1) && decide (v.1 <= m * n)

theorem genOuterVert_isOuterLayer (m n : Nat) (hm : 1 <= m) (i : Nat) (hi : i < n) :
    isOuterLayer m n (genOuterVert m n hm i hi) = true := by
  unfold isOuterLayer genOuterVert
  dsimp
  have hbound := pred_mul_add_lt m n i hm hi
  rw [decide_eq_true (by omega), decide_eq_true (by omega)]
  rfl

theorem genClosedHelm_outer_adj_char (m n i : Nat) (hm : 2 <= m) (hn : 3 <= n) (hi : i < n)
    (u : Fin (m * n + 1)) :
    (genClosedHelmGraph m n).adj (genOuterVert m n (le_one_of_le_two hm) i hi) u =
    ((u.1 == (genPenultVert m n hm i hi).1) ||
     (u.1 == (genOuterVert m n (le_one_of_le_two hm) (leftIdx n i) (leftIdx_lt n i (le_one_of_le_three hn))).1) ||
     (u.1 == (genOuterVert m n (le_one_of_le_two hm) (rightIdx n i) (rightIdx_lt n i (le_one_of_le_three hn))).1)) := by
  have hn1 : 1 <= n := le_one_of_le_three hn
  have hm1_eq : (m - 1) * n = (m - 2) * n + n := by
    have h1 : ((m - 2) + 1) * n = (m - 2) * n + n := Nat.succ_mul (m - 2) n
    have hs1 : (m - 2) + 1 = m - 1 := by omega
    rw [hs1] at h1
    exact h1
  have hm_eq : m * n = (m - 1) * n + n := by
    have h2 : ((m - 1) + 1) * n = (m - 1) * n + n := Nat.succ_mul (m - 1) n
    have hs2 : (m - 1) + 1 = m := by omega
    rw [hs2] at h2
    exact h2
  have hdist := left_right_self_distinct n i hn hi
  have hl_lt : leftIdx n i < n := leftIdx_lt n i hn1
  have hr_lt : rightIdx n i < n := rightIdx_lt n i hn1
  unfold genClosedHelmGraph genOuterVert genPenultVert
  dsimp
  cases huv : ((m - 1) * n + 1 + i == u.1) with
  | true =>
    have heq : u.1 = (m - 1) * n + 1 + i := (nat_eq_of_beq huv).symm
    have b1 : (u.1 == (m - 2) * n + 1 + i) = false := nat_beq_eq_false_of_ne (by omega)
    have b2 : (u.1 == (m - 1) * n + 1 + leftIdx n i) = false := nat_beq_eq_false_of_ne (by omega)
    have b3 : (u.1 == (m - 1) * n + 1 + rightIdx n i) = false := nat_beq_eq_false_of_ne (by omega)
    rw [b1, b2, b3]
    rfl
  | false =>
    have hne : (m - 1) * n + 1 + i ≠ u.1 := nat_ne_of_beq_eq_false huv
    have hv0 : ((m - 1) * n + 1 + i == 0) = false := nat_beq_eq_false_of_ne (by omega)
    rw [hv0]
    cases hu0 : (u.1 == 0) with
    | true =>
      have hu_eq0 : u.1 = 0 := nat_eq_of_beq hu0
      have hd_le : decide ((m - 1) * n + 1 + i <= n) = false := decide_eq_false (by omega)
      have b1 : (u.1 == (m - 2) * n + 1 + i) = false := nat_beq_eq_false_of_ne (by omega)
      have b2 : (u.1 == (m - 1) * n + 1 + leftIdx n i) = false := nat_beq_eq_false_of_ne (by omega)
      have b3 : (u.1 == (m - 1) * n + 1 + rightIdx n i) = false := nat_beq_eq_false_of_ne (by omega)
      rw [hd_le, b1, b2, b3, Bool.and_false]
      rfl
    | false =>
      have hu_pos : 1 <= u.1 := by have := nat_ne_of_beq_eq_false hu0; omega
      have hu_lt_mn : u.1 <= m * n := by have := u.2; omega
      dsimp
      have hv_sub : (m - 1) * n + 1 + i - 1 = (m - 1) * n + i := by omega
      have hv_dm := mul_add_div_mod_exact n hn1 (m - 1) i hi
      have hlay_v : layerIdx n ((m - 1) * n + 1 + i) = m - 1 := by
        unfold layerIdx; rw [hv_sub]; exact hv_dm.1
      have hsec_v : sectorIdx n ((m - 1) * n + 1 + i) = i := by
        unfold sectorIdx; rw [hv_sub]; exact hv_dm.2
      rw [hlay_v, hsec_v]
      have hno_above : (u.1 == (m - 1) * n + 1 + i + n) = false :=
        nat_beq_eq_false_of_ne (by omega)
      rw [hno_above, Bool.or_false]
      have hsp_eq : ((m - 1) * n + 1 + i == u.1 + n) = (u.1 == (m - 2) * n + 1 + i) :=
        nat_beq_congr (by omega) (by omega)
      rw [hsp_eq]
      cases hlay_eq : decide (m - 1 = layerIdx n u.1) with
      | true =>
        have hklay : (u.1 - 1) / n = m - 1 := (of_decide_eq_true hlay_eq).symm
        have hdiv_mod := Nat.div_add_mod (u.1 - 1) n
        rw [hklay, Nat.mul_comm n (m - 1)] at hdiv_mod
        let j := sectorIdx n u.1
        have hj_lt : j < n := Nat.mod_lt (u.1 - 1) hn1
        have hu_val : u.1 = (m - 1) * n + 1 + j := by
          unfold j sectorIdx at *
          omega
        rw [cycAdj_eq_left_or_right n i j hn hi hj_lt]
        have hnot_pen : (u.1 == (m - 2) * n + 1 + i) = false :=
          nat_beq_eq_false_of_ne (by omega)
        have hbL : (j == leftIdx n i) = (u.1 == (m - 1) * n + 1 + leftIdx n i) :=
          nat_beq_congr (by omega) (by omega)
        have hbR : (j == rightIdx n i) = (u.1 == (m - 1) * n + 1 + rightIdx n i) :=
          nat_beq_congr (by omega) (by omega)
        rw [hnot_pen, hbL, hbR]
        cases (u.1 == (m - 1) * n + 1 + leftIdx n i) <;>
          cases (u.1 == (m - 1) * n + 1 + rightIdx n i) <;> rfl
      | false =>
        have hnot_lay : (u.1 - 1) / n ≠ m - 1 := fun h => of_decide_eq_false hlay_eq h.symm
        have hnot_L : (u.1 == (m - 1) * n + 1 + leftIdx n i) = false := by
          apply nat_beq_eq_false_of_ne
          intro heq
          have hsub : u.1 - 1 = (m - 1) * n + leftIdx n i := by omega
          have hdm := (mul_add_div_mod_exact n hn1 (m - 1) (leftIdx n i) hl_lt).1
          rw [<- hsub] at hdm
          exact hnot_lay hdm
        have hnot_R : (u.1 == (m - 1) * n + 1 + rightIdx n i) = false := by
          apply nat_beq_eq_false_of_ne
          intro heq
          have hsub : u.1 - 1 = (m - 1) * n + rightIdx n i := by omega
          have hdm := (mul_add_div_mod_exact n hn1 (m - 1) (rightIdx n i) hr_lt).1
          rw [<- hsub] at hdm
          exact hnot_lay hdm
        rw [hnot_L, hnot_R]
        cases (u.1 == (m - 2) * n + 1 + i) <;> rfl

theorem genClosedHelm_outer_blueNeighbors_eq (m n i : Nat) (hm : 2 <= m) (hn : 3 <= n)
    (hi : i < n) (B : Fin (m * n + 1) -> Bool) :
    blueNeighbors (genClosedHelmGraph m n) B (genOuterVert m n (le_one_of_le_two hm) i hi) =
    b2Count3
      (B (genPenultVert m n hm i hi))
      (B (genOuterVert m n (le_one_of_le_two hm) (leftIdx n i) (leftIdx_lt n i (le_one_of_le_three hn))))
      (B (genOuterVert m n (le_one_of_le_two hm) (rightIdx n i) (rightIdx_lt n i (le_one_of_le_three hn)))) := by
  have hm1_eq : (m - 1) * n = (m - 2) * n + n := by
    have h1 : ((m - 2) + 1) * n = (m - 2) * n + n := Nat.succ_mul (m - 2) n
    have hs1 : (m - 2) + 1 = m - 1 := by omega
    rw [hs1] at h1
    exact h1
  have hdist := left_right_self_distinct n i hn hi
  have hl_lt : leftIdx n i < n := leftIdx_lt n i (le_one_of_le_three hn)
  have hr_lt : rightIdx n i < n := rightIdx_lt n i (le_one_of_le_three hn)
  apply blueNeighbors_eq_b2Count3_of_adj (genClosedHelmGraph m n) B
    (genOuterVert m n (le_one_of_le_two hm) i hi)
    (genPenultVert m n hm i hi)
    (genOuterVert m n (le_one_of_le_two hm) (leftIdx n i) hl_lt)
    (genOuterVert m n (le_one_of_le_two hm) (rightIdx n i) hr_lt)
  · unfold genPenultVert genOuterVert; dsimp; omega
  · unfold genPenultVert genOuterVert; dsimp; omega
  · unfold genOuterVert; dsimp; omega
  · exact genClosedHelm_outer_adj_char m n i hm hn hi

theorem genClosedHelm_outer_deg_eq_three (m n i : Nat) (hm : 2 <= m) (hn : 3 <= n)
    (hi : i < n) :
    vertexDeg (genClosedHelmGraph m n) (genOuterVert m n (le_one_of_le_two hm) i hi) = 3 := by
  rw [vertexDeg_eq_blueNeighbors_true, genClosedHelm_outer_blueNeighbors_eq m n i hm hn hi]
  rfl

def genOuterCycleMap (m n : Nat) (hm : 1 <= m) (hn : 1 <= n) (i : Nat) : Fin (m * n + 1) :=
  genOuterVert m n hm (i % n) (Nat.mod_lt i hn)

theorem genOuterCycleMap_eq_of_lt (m n : Nat) (hm : 1 <= m) (hn : 1 <= n)
    (i : Nat) (hi : i < n) :
    genOuterCycleMap m n hm hn i = genOuterVert m n hm i hi := by
  unfold genOuterCycleMap genOuterVert
  apply Fin.ext
  dsimp
  rw [Nat.mod_eq_of_lt hi]

theorem genOuterCycleMap_adj_succ (m n : Nat) (hm : 2 <= m) (hn : 3 <= n)
    (i : Nat) (hi : i < n) :
    (genClosedHelmGraph m n).adj
      (genOuterCycleMap m n (le_one_of_le_two hm) (le_one_of_le_three hn) i)
      (genOuterCycleMap m n (le_one_of_le_two hm) (le_one_of_le_three hn) ((i + 1) % n)) = true ∧
    (genClosedHelmGraph m n).adj
      (genOuterCycleMap m n (le_one_of_le_two hm) (le_one_of_le_three hn) ((i + 1) % n))
      (genOuterCycleMap m n (le_one_of_le_two hm) (le_one_of_le_three hn) i) = true := by
  have hm1 : 1 <= m := le_one_of_le_two hm
  have hn1 : 1 <= n := le_one_of_le_three hn
  have hi_next : (i + 1) % n < n := Nat.mod_lt _ hn1
  have h1 : (genClosedHelmGraph m n).adj
      (genOuterCycleMap m n hm1 hn1 i)
      (genOuterCycleMap m n hm1 hn1 ((i + 1) % n)) = true := by
    rw [genOuterCycleMap_eq_of_lt m n hm1 hn1 i hi,
        genOuterCycleMap_eq_of_lt m n hm1 hn1 ((i + 1) % n) hi_next,
        genClosedHelm_outer_adj_char m n i hm hn hi]
    unfold genOuterVert rightIdx
    dsimp
    rw [nat_beq_refl]
    cases (((m - 1) * n + 1 + (i + 1) % n == (genPenultVert m n hm i hi).1) ||
           ((m - 1) * n + 1 + (i + 1) % n == (m - 1) * n + 1 + leftIdx n i)) <;> rfl
  have h2 : (genClosedHelmGraph m n).adj
      (genOuterCycleMap m n hm1 hn1 ((i + 1) % n))
      (genOuterCycleMap m n hm1 hn1 i) = true := by
    rw [genClosedHelmGraph_symm]
    exact h1
  exact ⟨h1, h2⟩

theorem genClosedHelm_r3_zero_outer_seeds_forever_white (m n : Nat)
    (hm : 2 <= m) (hn : 3 <= n) (seq : List (Option (Fin (m * n + 1))))
    (hseeds : countSeeds (isOuterLayer m n) seq = 0) :
    ∀ v : Fin (m * n + 1), isOuterLayer m n v = true ->
      runRoundsR 3 (genClosedHelmGraph m n) seq v = false := by
  have hm1 : 1 <= m := le_one_of_le_two hm
  have hn1 : 1 <= n := le_one_of_le_three hn
  have hm_eq : m * n = (m - 1) * n + n := by
    have h2 : ((m - 1) + 1) * n = (m - 1) * n + n := Nat.succ_mul (m - 1) n
    have hs2 : (m - 1) + 1 = m := by omega
    rw [hs2] at h2
    exact h2
  apply unseeded_deg_le_r_core_forever_white 3 (genClosedHelmGraph m n) (isOuterLayer m n) seq
  · intro v hv
    unfold isOuterLayer at hv
    cases hd1 : decide ((m - 1) * n + 1 <= v.1) with
    | false => rw [hd1] at hv; exact Bool.noConfusion hv
    | true =>
      rw [hd1, Bool.true_and] at hv
      have hlo : (m - 1) * n + 1 <= v.1 := of_decide_eq_true hd1
      have hhi : v.1 <= m * n := of_decide_eq_true hv
      let i := v.1 - ((m - 1) * n + 1)
      have hi : i < n := by omega
      have hv_eq : v = genOuterVert m n hm1 i hi := by
        apply Fin.ext
        unfold genOuterVert
        dsimp
        omega
      rw [hv_eq, genClosedHelm_outer_deg_eq_three m n i hm hn hi]
      exact Nat.le_refl 3
  · intro v hv
    unfold isOuterLayer at hv
    cases hd1 : decide ((m - 1) * n + 1 <= v.1) with
    | false => rw [hd1] at hv; exact Bool.noConfusion hv
    | true =>
      rw [hd1, Bool.true_and] at hv
      have hlo : (m - 1) * n + 1 <= v.1 := of_decide_eq_true hd1
      have hhi : v.1 <= m * n := of_decide_eq_true hv
      let i := v.1 - ((m - 1) * n + 1)
      have hi : i < n := by omega
      have hv_eq : v = genOuterCycleMap m n hm1 hn1 i := by
        rw [genOuterCycleMap_eq_of_lt m n hm1 hn1 i hi]
        apply Fin.ext
        unfold genOuterVert
        dsimp
        omega
      refine ⟨genOuterCycleMap m n hm1 hn1 ((i + 1) % n), ?_, ?_⟩
      · rw [genOuterCycleMap_eq_of_lt m n hm1 hn1 ((i + 1) % n) (Nat.mod_lt _ hn1)]
        exact genOuterVert_isOuterLayer m n hm1 ((i + 1) % n) (Nat.mod_lt _ hn1)
      · rw [hv_eq]
        exact (genOuterCycleMap_adj_succ m n hm hn i hi).1
  · exact hseeds

theorem genClosedHelm_r3_outer_arc_len2_forever_white (m n s L : Nat)
    (hm : 2 <= m) (hn : 3 <= n) (hL : 2 <= L)
    (seq : List (Option (Fin (m * n + 1))))
    (harc : ∀ t : Nat, t < L -> ∀ src, src ∈ seq ->
      srcPred src (genOuterCycleMap m n (le_one_of_le_two hm) (le_one_of_le_three hn) ((s + t) % n)) = false) :
    ∀ t : Nat, t < L ->
      runRoundsR 3 (genClosedHelmGraph m n) seq
        (genOuterCycleMap m n (le_one_of_le_two hm) (le_one_of_le_three hn) ((s + t) % n)) = false := by
  have hm1 : 1 <= m := le_one_of_le_two hm
  have hn1 : 1 <= n := le_one_of_le_three hn
  apply cycle_unseeded_arc_ge2_forever_white 3 n s L (genClosedHelmGraph m n)
    (genOuterCycleMap m n hm1 hn1) seq hn1 hL
  · intro i hi
    rw [genOuterCycleMap_eq_of_lt m n hm1 hn1 i hi,
        genClosedHelm_outer_deg_eq_three m n i hm hn hi]
    exact Nat.le_refl 3
  · intro i hi
    exact genOuterCycleMap_adj_succ m n hm hn i hi
  · exact harc

theorem genClosedHelm_r3_outer_seeds_ge_ceil_half (m n : Nat)
    (hm : 2 <= m) (hn : 3 <= n) (seq : List (Option (Fin (m * n + 1))))
    (hburn : AllBlue (m * n + 1) (runRoundsR 3 (genClosedHelmGraph m n) seq)) :
    n <= 2 * countSeeds (isOuterLayer m n) seq ∧
    (n + 1) / 2 <= countSeeds (isOuterLayer m n) seq := by
  have hm1 : 1 <= m := le_one_of_le_two hm
  have hn1 : 1 <= n := le_one_of_le_three hn
  apply cycle_deg_le_r_ceil_half_seeds_lower_bound 3 n (genClosedHelmGraph m n)
    (isOuterLayer m n) (genOuterCycleMap m n hm1 hn1) seq (le_two_of_le_three hn)
  · intro i j hi hj heq
    rw [genOuterCycleMap_eq_of_lt m n hm1 hn1 i hi,
        genOuterCycleMap_eq_of_lt m n hm1 hn1 j hj] at heq
    have hval : (m - 1) * n + 1 + i = (m - 1) * n + 1 + j := congrArg Fin.val heq
    omega
  · intro i hi
    rw [genOuterCycleMap_eq_of_lt m n hm1 hn1 i hi]
    exact genOuterVert_isOuterLayer m n hm1 i hi
  · intro i hi
    rw [genOuterCycleMap_eq_of_lt m n hm1 hn1 i hi,
        genClosedHelm_outer_deg_eq_three m n i hm hn hi]
    exact Nat.le_refl 3
  · intro i hi
    exact genOuterCycleMap_adj_succ m n hm hn i hi
  · intro i _
    exact hburn _

theorem genClosedHelm_r3_burnsIn_lower_bound (m n k : Nat)
    (hm : 2 <= m) (hn : 3 <= n)
    (hburn : BurnsInR (genClosedHelmGraph m n) 3 k) :
    (n + 1) / 2 <= k := by
  rcases hburn with ⟨seq, hlen, hall⟩
  have hseeds := (genClosedHelm_r3_outer_seeds_ge_ceil_half m n hm hn seq hall).2
  have hle := countSeeds_le_length (isOuterLayer m n) seq
  rw [<- hlen]
  exact Nat.le_trans hseeds hle

theorem genClosedHelm_r_gt_3_outer_immune_lower_bound (m n r k : Nat)
    (hm : 2 <= m) (hn : 3 <= n) (hr : 4 <= r)
    (hburn : BurnsInR (genClosedHelmGraph m n) r k) :
    n <= k := by
  have hm1 : 1 <= m := le_one_of_le_two hm
  have hn1 : 1 <= n := le_one_of_le_three hn
  have himm := immune_lower_bound_of_burnsInR r k (genClosedHelmGraph m n) hburn
  let cyc := genOuterCycleMap m n hm1 hn1
  have hinj : ∀ i j : Nat, i < n -> j < n -> cyc i = cyc j -> i = j := by
    intro i j hi hj heq
    dsimp [cyc] at heq
    rw [genOuterCycleMap_eq_of_lt m n hm1 hn1 i hi,
        genOuterCycleMap_eq_of_lt m n hm1 hn1 j hj] at heq
    have hval : (m - 1) * n + 1 + i = (m - 1) * n + 1 + j := congrArg Fin.val heq
    omega
  have hcomp := countRange_comp_le_countFinAux
    (fun v => decide (vertexDeg (genClosedHelmGraph m n) v < r)) cyc n hinj
  have htrue :
      countRange (fun i => decide (vertexDeg (genClosedHelmGraph m n) (cyc i) < r)) n = n := by
    apply countRange_const_true
    intro d hdn
    apply decide_eq_true
    dsimp [cyc]
    rw [genOuterCycleMap_eq_of_lt m n hm1 hn1 d hdn,
        genClosedHelm_outer_deg_eq_three m n d hm hn hdn]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) hr
  rw [htrue] at hcomp
  exact Nat.le_trans hcomp himm

end AlpLab.GenClosedHelmRBurning

#print axioms AlpLab.GenClosedHelmRBurning.nat_beq_refl
#print axioms AlpLab.GenClosedHelmRBurning.nat_beq_of_eq
#print axioms AlpLab.GenClosedHelmRBurning.nat_eq_of_beq
#print axioms AlpLab.GenClosedHelmRBurning.nat_beq_eq_false_of_ne
#print axioms AlpLab.GenClosedHelmRBurning.nat_ne_of_beq_eq_false
#print axioms AlpLab.GenClosedHelmRBurning.nat_beq_congr
#print axioms AlpLab.GenClosedHelmRBurning.fin_eq_of_val_beq
#print axioms AlpLab.GenClosedHelmRBurning.bool_if_le_of_imp
#print axioms AlpLab.GenClosedHelmRBurning.bool_if_or_disjoint
#print axioms AlpLab.GenClosedHelmRBurning.bool_or_and_distrib_right
#print axioms AlpLab.GenClosedHelmRBurning.le_one_of_le_two
#print axioms AlpLab.GenClosedHelmRBurning.le_one_of_le_three
#print axioms AlpLab.GenClosedHelmRBurning.le_two_of_le_three
#print axioms AlpLab.GenClosedHelmRBurning.countFinAux_succ
#print axioms AlpLab.GenClosedHelmRBurning.countFinAux_congr_lt
#print axioms AlpLab.GenClosedHelmRBurning.countFinAux_congr
#print axioms AlpLab.GenClosedHelmRBurning.countFinAux_all_false
#print axioms AlpLab.GenClosedHelmRBurning.countFinAux_mono_lt
#print axioms AlpLab.GenClosedHelmRBurning.countFinAux_mono
#print axioms AlpLab.GenClosedHelmRBurning.countFinAux_le_add_steps
#print axioms AlpLab.GenClosedHelmRBurning.countFinAux_mono_le
#print axioms AlpLab.GenClosedHelmRBurning.blueNeighbors_le_vertexDeg
#print axioms AlpLab.GenClosedHelmRBurning.countFinAux_strict_lt
#print axioms AlpLab.GenClosedHelmRBurning.countFinAux_diff_false
#print axioms AlpLab.GenClosedHelmRBurning.countFinAux_two_diff_false
#print axioms AlpLab.GenClosedHelmRBurning.immune_no_contagion
#print axioms AlpLab.GenClosedHelmRBurning.immune_roundStepR_eq
#print axioms AlpLab.GenClosedHelmRBurning.immune_runRoundsAuxR_or
#print axioms AlpLab.GenClosedHelmRBurning.immune_must_be_seeded
#print axioms AlpLab.GenClosedHelmRBurning.seededIn_of_mem
#print axioms AlpLab.GenClosedHelmRBurning.mem_of_seededIn
#print axioms AlpLab.GenClosedHelmRBurning.countSeeds_le_length
#print axioms AlpLab.GenClosedHelmRBurning.countFinAux_single_diff
#print axioms AlpLab.GenClosedHelmRBurning.countFinAux_seededIn_le_countSeeds
#print axioms AlpLab.GenClosedHelmRBurning.immune_burned_le_countSeeds
#print axioms AlpLab.GenClosedHelmRBurning.immune_burned_le_seq_length
#print axioms AlpLab.GenClosedHelmRBurning.immune_lower_bound_of_burnsInR
#print axioms AlpLab.GenClosedHelmRBurning.deg_le_r_white_neighbor_no_contagion
#print axioms AlpLab.GenClosedHelmRBurning.mutual_deadlock_roundStepR
#print axioms AlpLab.GenClosedHelmRBurning.mutual_deadlock_pair_forever_white_aux
#print axioms AlpLab.GenClosedHelmRBurning.mutual_deadlock_pair_forever_white
#print axioms AlpLab.GenClosedHelmRBurning.adj_deg_le_r_not_both_unseeded
#print axioms AlpLab.GenClosedHelmRBurning.adj_deg_le_r_must_seed_one
#print axioms AlpLab.GenClosedHelmRBurning.unseeded_deg_le_r_core_forever_white_aux
#print axioms AlpLab.GenClosedHelmRBurning.unseeded_deg_le_r_core_forever_white
#print axioms AlpLab.GenClosedHelmRBurning.countSeeds_mono
#print axioms AlpLab.GenClosedHelmRBurning.countSeeds_disjoint_or
#print axioms AlpLab.GenClosedHelmRBurning.countSeeds_pos_of_mem
#print axioms AlpLab.GenClosedHelmRBurning.deadlock_pair_countSeeds_pos
#print axioms AlpLab.GenClosedHelmRBurning.pairPred_disjoint_pairListSupport
#print axioms AlpLab.GenClosedHelmRBurning.disjoint_deadlock_pairs_support_bound
#print axioms AlpLab.GenClosedHelmRBurning.pairListSupport_sub_of_endpoints
#print axioms AlpLab.GenClosedHelmRBurning.disjoint_deadlock_pairs_seed_lower_bound
#print axioms AlpLab.GenClosedHelmRBurning.disjoint_deadlock_pairs_burnsInR_lower_bound
#print axioms AlpLab.GenClosedHelmRBurning.countRange_succ
#print axioms AlpLab.GenClosedHelmRBurning.countRange_const_true
#print axioms AlpLab.GenClosedHelmRBurning.mod_succ_eq_succ_mod
#print axioms AlpLab.GenClosedHelmRBurning.cycle_unseeded_arc_ge2_forever_white
#print axioms AlpLab.GenClosedHelmRBurning.countRange_shift_prefix
#print axioms AlpLab.GenClosedHelmRBurning.countRange_shift_cycle_eq
#print axioms AlpLab.GenClosedHelmRBurning.countRange_adj_or_sum_ge
#print axioms AlpLab.GenClosedHelmRBurning.countRange_no_adj_false_cycle
#print axioms AlpLab.GenClosedHelmRBurning.mem_prefix_of_seenPrefix
#print axioms AlpLab.GenClosedHelmRBurning.countRange_comp_le_countFinAux_seen
#print axioms AlpLab.GenClosedHelmRBurning.countRange_comp_le_countFinAux
#print axioms AlpLab.GenClosedHelmRBurning.cycle_deg_le_r_ceil_half_seeds_lower_bound
#print axioms AlpLab.GenClosedHelmRBurning.genClosedHelmGraph_loopless
#print axioms AlpLab.GenClosedHelmRBurning.cycAdj_symm
#print axioms AlpLab.GenClosedHelmRBurning.bool_or_right_comm3
#print axioms AlpLab.GenClosedHelmRBurning.genClosedHelmGraph_symm
#print axioms AlpLab.GenClosedHelmRBurning.mul_add_div_mod_exact
#print axioms AlpLab.GenClosedHelmRBurning.genClosedHelmGraph_two_adj_eq
#print axioms AlpLab.GenClosedHelmRBurning.countFinAux_ind_aux
#print axioms AlpLab.GenClosedHelmRBurning.countFinAux_ind_single
#print axioms AlpLab.GenClosedHelmRBurning.countFinAux_or_disjoint
#print axioms AlpLab.GenClosedHelmRBurning.vertexDeg_eq_blueNeighbors_true
#print axioms AlpLab.GenClosedHelmRBurning.blueNeighbors_eq_b2Count3_of_adj
#print axioms AlpLab.GenClosedHelmRBurning.blueNeighbors_eq_b2Count4_of_adj
#print axioms AlpLab.GenClosedHelmRBurning.leftIdx_lt
#print axioms AlpLab.GenClosedHelmRBurning.rightIdx_lt
#print axioms AlpLab.GenClosedHelmRBurning.leftIdx_val
#print axioms AlpLab.GenClosedHelmRBurning.rightIdx_val
#print axioms AlpLab.GenClosedHelmRBurning.left_right_self_distinct
#print axioms AlpLab.GenClosedHelmRBurning.cycAdj_eq_left_or_right
#print axioms AlpLab.GenClosedHelmRBurning.closedHelm_hub_prefix_eq
#print axioms AlpLab.GenClosedHelmRBurning.closedHelm_hub_tail_const
#print axioms AlpLab.GenClosedHelmRBurning.closedHelm_hub_blueNeighbors_eq
#print axioms AlpLab.GenClosedHelmRBurning.closedHelm_hub_deg_eq_n
#print axioms AlpLab.GenClosedHelmRBurning.closedHelm_outer_adj_char
#print axioms AlpLab.GenClosedHelmRBurning.closedHelm_outer_blueNeighbors_eq
#print axioms AlpLab.GenClosedHelmRBurning.closedHelm_outer_deg_eq_three
#print axioms AlpLab.GenClosedHelmRBurning.closedHelm_inner_adj_char
#print axioms AlpLab.GenClosedHelmRBurning.closedHelm_inner_blueNeighbors_eq
#print axioms AlpLab.GenClosedHelmRBurning.closedHelm_inner_deg_eq_four
#print axioms AlpLab.GenClosedHelmRBurning.closedHelm_hub_roundStepR_eq
#print axioms AlpLab.GenClosedHelmRBurning.closedHelm_inner_roundStepR_eq
#print axioms AlpLab.GenClosedHelmRBurning.closedHelm_outer_roundStepR_eq
#print axioms AlpLab.GenClosedHelmRBurning.pred_mul_add_lt
#print axioms AlpLab.GenClosedHelmRBurning.sub2_mul_add_lt
#print axioms AlpLab.GenClosedHelmRBurning.genOuterVert_isOuterLayer
#print axioms AlpLab.GenClosedHelmRBurning.genClosedHelm_outer_adj_char
#print axioms AlpLab.GenClosedHelmRBurning.genClosedHelm_outer_blueNeighbors_eq
#print axioms AlpLab.GenClosedHelmRBurning.genClosedHelm_outer_deg_eq_three
#print axioms AlpLab.GenClosedHelmRBurning.genOuterCycleMap_eq_of_lt
#print axioms AlpLab.GenClosedHelmRBurning.genOuterCycleMap_adj_succ
#print axioms AlpLab.GenClosedHelmRBurning.genClosedHelm_r3_zero_outer_seeds_forever_white
#print axioms AlpLab.GenClosedHelmRBurning.genClosedHelm_r3_outer_arc_len2_forever_white
#print axioms AlpLab.GenClosedHelmRBurning.genClosedHelm_r3_outer_seeds_ge_ceil_half
#print axioms AlpLab.GenClosedHelmRBurning.genClosedHelm_r3_burnsIn_lower_bound
#print axioms AlpLab.GenClosedHelmRBurning.genClosedHelm_r_gt_3_outer_immune_lower_bound
