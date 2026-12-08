/-!
# Erdos Problem #1032: Extended Backtrack Refutation Engine and n=15..16 (delta >= 4) 4-Critical Witnesses

Pure `Init` Lean 4.36.0 formalization (`--trust=0 -DwarningAsError=true`, zero `Mathlib`, zero `sorry`,
zero `native_decide`, zero custom axioms, zero ASCII-36 bytes).

## Scope & Verification Boundary (Honest Audit Header)
- **Universally proved in Lean (symbolic induction / structural proofs, zero `decide` on arbitrary graphs):**
  1. `has3Coloring_deleteEdge_of_natList` & `all_edge_deletions_3colorable_of_natTable`: Division-free
     `List (List Nat)` 3-coloring witness table soundness over arbitrary `SimpleGraph`.
  2. `all_degrees_eq_of_check`, `all_degrees_ge_of_check`, `no_isolated_of_check`, &
     `four_critical_of_edge_critical_no_isolated`: Universal degree and vertex-criticality reductions.
  3. `not_four_critical_of_deleteEdge_not_3colorable`: Universal refutation lemma certifying
     `¬ IsFourCritical g` whenever deleting an edge `e ∈ g.edges` leaves a non-3-colorable graph.
  4. `strictly_non_regular_of_deg_lt`: Universal structural lemma certifying that if two vertices
     have `degree g u < degree g v`, then `g` is not `d`-regular for any `d`.
  5. `evalOrder3ColorNodes_fst_eq` & `evalOrder3ColorFCNodes_fst_eq`: Exact functional equivalence
     between the boolean decision engines (`checkOrder3Color`, `checkOrder3ColorFC`) and their
     node-counting counterparts (`evalOrder3ColorNodes`, `evalOrder3ColorFCNodes`) for all neighbor
     maps, vertex orderings, and partial color assignments.
  6. `evalOrder3ColorFCNodes_le_btNodes`: Universal node-dominance theorem proving by structural
     induction on `order` that on every UNSAT subtree (`checkOrder3Color nbrs order assigned = false`),
     neighbor-scoped forward-checking pruning (`evalOrder3ColorFCNodes`) visits at most as many
     search nodes as classic `evalOrder3ColorNodes`.
  7. `not_has3Coloring_of_backtrack`, `not_has3Coloring_of_fc_backtrack`,
     `not_has3Coloring_of_triangle_backtrack`, & `not_has3Coloring_of_triangle_fc_backtrack`:
     Universal `S_3` symmetry-broken backtrack soundness theorems for both 1-edge `(u, v) -> (0, 1)`
     and 3-vertex triangle `(u, v, w) -> (0, 1, 2)` anchors.
- **Finitely verified in Lean (definitional kernel `rfl` certificate evaluation on concrete graphs):**
  8. Eight pairwise non-isomorphic `n = 15..16`, `delta >= 4` 4-critical graphs spanning both
     4-regular (`m = 2n`) and strictly non-regular (`m > 2n`, `Delta in {5, 6}`) regimes:
     - `g15TriFreeZ5` (`n=15, m=30`, 4-regular, triangle-free `Z_5`-tricirculant, `153 -> 103` nodes),
     - `g15Reg4` (`n=15, m=30`, 4-regular, 5 triangles, `68 -> 52` nodes),
     - `g15NonReg31` (`n=15, m=31`, non-regular `4^13 5^2`, `37 -> 29` nodes),
     - `g15NonReg32` (`n=15, m=32`, non-regular `4^11 5^4`, `41 -> 32` nodes),
     - `g16QuadZ4` (`n=16, m=32`, 4-regular `Z_4`-quadricirculant, `111 -> 77` nodes),
     - `g16Reg4Seed` (`n=16, m=32`, 4-regular 3-triangle witness, `100 -> 80` nodes),
     - `g16NonReg33` (`n=16, m=33`, non-regular `4^14 5^2`, `117 -> 87` nodes),
     - `g16NonReg34` (`n=16, m=34`, non-regular `4^13 5^2 6^1`, `35 -> 27` nodes).
  9. Two `n = 15..16` 4-regular non-3-colorable negative controls (`g15NegReg4` and `g16NegCirc12`),
     formally proved `¬ Has3Coloring` and `¬ IsFourCritical`.
  Note: `decide` is used solely on finite `Fin 3` symmetry helper lemmas (`permFin3_*`) and four
  concrete integer inequalities (`< 15`, `< 16`, `4 < 5`, `4 < 6`). All graph coloring, edge-deletion,
  and node-trace evaluations reduce directly by `rfl` in the Lean 4 `--trust=0` kernel.
- **NOT proved in this Lean file:**
  Does not resolve the asymptotic open question of Erdos Problem #1032 (`delta(G) >= c * n`) or
  prove an unconditional `g(15) <= 4` / `g(16) <= 4` upper bound across arbitrary unrestricted graphs.
  Exhaustive `0 / 60,848` non-existence of `delta >= 4` 4-critical `2 x 8` bicirculants at `n = 16`
  and `0` circulants at `n = 15..16` are verified in the companion Python suite.
-/

set_option autoImplicit false

namespace AlpLab.Erdos1032BacktrackN15N16

structure SimpleGraph where
  n : Nat
  edges : List (Nat × Nat)
  deriving Repr, DecidableEq

abbrev NbrMap := Nat -> List Nat

def IsProper3Coloring (g : SimpleGraph) (c : Nat -> Fin 3) : Prop :=
  forall e, e ∈ g.edges -> c e.1 ≠ c e.2

def Has3Coloring (g : SimpleGraph) : Prop :=
  Exists (fun c : Nat -> Fin 3 => IsProper3Coloring g c)

def IsFourChromatic (g : SimpleGraph) : Prop :=
  ¬ Has3Coloring g

def deleteEdge (g : SimpleGraph) (e : Nat × Nat) : SimpleGraph :=
  { n := g.n, edges := g.edges.filter (fun e' => !(e' == e)) }

def deleteVertex (g : SimpleGraph) (v : Nat) : SimpleGraph :=
  { n := g.n, edges := g.edges.filter (fun e => e.1 != v && e.2 != v) }

def degree (g : SimpleGraph) (v : Nat) : Nat :=
  (g.edges.filter (fun e => e.1 == v || e.2 == v)).length

def IsFourCritical (g : SimpleGraph) : Prop :=
  IsFourChromatic g ∧
  (forall e, e ∈ g.edges -> Has3Coloring (deleteEdge g e)) ∧
  (forall v : Fin g.n, Has3Coloring (deleteVertex g v.val))

def fin3OfNat : Nat -> Fin 3
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | _ => ⟨2, by decide⟩

def norm3 : Nat -> Nat
  | 0 => 0
  | 1 => 1
  | _ => 2

private theorem fin3OfNat_ne {a b : Nat} (h : (!(Nat.beq (norm3 a) (norm3 b))) = true) :
    fin3OfNat a ≠ fin3OfNat b := by
  cases a with
  | zero =>
    cases b with
    | zero => cases h
    | succ b1 => cases b1 <;> intro heq <;> cases heq
  | succ a1 =>
    cases a1 with
    | zero =>
      cases b with
      | zero => intro heq; cases heq
      | succ b1 =>
        cases b1 with
        | zero => cases h
        | succ _ => intro heq; cases heq
    | succ _ =>
      cases b with
      | zero => intro heq; cases heq
      | succ b1 =>
        cases b1 with
        | zero => intro heq; cases heq
        | succ _ => cases h

def checkNatColsExcept (g : SimpleGraph) (skip : Nat × Nat) (cols : List Nat) : Bool :=
  g.edges.all (fun e => (Nat.beq e.1 skip.1 && Nat.beq e.2 skip.2) || !(Nat.beq (norm3 (cols.getD e.1 0)) (norm3 (cols.getD e.2 0))))

theorem has3Coloring_deleteEdge_of_natList (g : SimpleGraph) (skip : Nat × Nat)
    (cols : List Nat) (h : checkNatColsExcept g skip cols = true) :
    Has3Coloring (deleteEdge g skip) := by
  refine ⟨fun u => fin3OfNat (cols.getD u 0), ?_⟩
  intro e he
  simp only [deleteEdge, List.mem_filter] at he
  have hall := List.all_eq_true.mp h e he.1
  have hsk : (Nat.beq e.1 skip.1 && Nat.beq e.2 skip.2) = false := by
    cases h1 : Nat.beq e.1 skip.1 <;> cases h2 : Nat.beq e.2 skip.2 <;> simp_all [Nat.beq_eq]
    rcases e with ⟨e1, e2⟩; rcases skip with ⟨s1, s2⟩
    simp only at h1 h2; subst h1; subst h2; simp at he
  rw [hsk] at hall; simp only [Bool.false_or] at hall
  exact fin3OfNat_ne hall

def checkEdgeTable3Colorable : SimpleGraph -> List (Nat × Nat) -> List (List Nat) -> Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | g, e :: es, c :: cs => checkNatColsExcept g e c && checkEdgeTable3Colorable g es cs

private theorem checkEdgeTable3Colorable_sound (g : SimpleGraph) :
    forall (es : List (Nat × Nat)) (cs : List (List Nat)),
      checkEdgeTable3Colorable g es cs = true ->
      forall e, e ∈ es -> Has3Coloring (deleteEdge g e) := by
  intro es
  induction es with
  | nil => intro _ _ _ hmem; cases hmem
  | cons e0 rest ih =>
    intro cs h e he
    cases cs with
    | nil => cases h
    | cons c0 crest =>
      simp only [checkEdgeTable3Colorable, Bool.and_eq_true] at h
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact has3Coloring_deleteEdge_of_natList g e c0 h.1
      · exact ih crest h.2 e he

theorem all_edge_deletions_3colorable_of_natTable (g : SimpleGraph)
    (cs : List (List Nat))
    (h : checkEdgeTable3Colorable g g.edges cs = true) :
    forall e, e ∈ g.edges -> Has3Coloring (deleteEdge g e) :=
  checkEdgeTable3Colorable_sound g g.edges cs h

def checkAllDegreesEq (g : SimpleGraph) (d : Nat) : Bool :=
  (List.range g.n).all (fun v => degree g v == d)

theorem all_degrees_eq_of_check (g : SimpleGraph) (d : Nat)
    (h : checkAllDegreesEq g d = true) : forall v : Fin g.n, degree g v.val = d := by
  intro v
  have hall := List.all_eq_true.mp h v.val (List.mem_range.mpr v.isLt)
  exact beq_iff_eq.mp hall

def checkAllDegreesGe (g : SimpleGraph) (d : Nat) : Bool :=
  (List.range g.n).all (fun v => decide (d ≤ degree g v))

theorem all_degrees_ge_of_check (g : SimpleGraph) (d : Nat)
    (h : checkAllDegreesGe g d = true) : forall v : Fin g.n, d ≤ degree g v.val := by
  intro v
  have hall := List.all_eq_true.mp h v.val (List.mem_range.mpr v.isLt)
  exact of_decide_eq_true hall

def checkNoIsolated (g : SimpleGraph) : Bool :=
  (List.range g.n).all (fun v => g.edges.any (fun e => e.1 == v || e.2 == v))

theorem no_isolated_of_check (g : SimpleGraph) (h : checkNoIsolated g = true) :
    forall v : Fin g.n, Exists (fun e => e ∈ g.edges ∧ (e.1 = v.val ∨ e.2 = v.val)) := by
  intro v
  have hall := List.all_eq_true.mp h v.val (List.mem_range.mpr v.isLt)
  simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hall
  rcases hall with ⟨e, he, hinc⟩
  exact ⟨e, he, hinc⟩

theorem four_critical_of_edge_critical_no_isolated (g : SimpleGraph)
    (hnot3 : IsFourChromatic g)
    (hecrit : forall e, e ∈ g.edges -> Has3Coloring (deleteEdge g e))
    (hnoiso : forall v : Fin g.n, Exists (fun e => e ∈ g.edges ∧ (e.1 = v.val ∨ e.2 = v.val))) :
    IsFourCritical g := by
  refine ⟨hnot3, hecrit, ?_⟩
  intro v
  rcases hnoiso v with ⟨e0, he0, hinc⟩
  rcases hecrit e0 he0 with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  intro e he
  simp only [deleteVertex, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at he
  rcases he with ⟨heg, h1, h2⟩
  have hne : e ≠ e0 := by
    intro heq
    subst heq
    cases hinc with
    | inl h => exact h1 h
    | inr h => exact h2 h
  have hde : e ∈ (deleteEdge g e0).edges := by
    simp [deleteEdge, heg, hne]
  exact hc e hde

theorem not_four_critical_of_deleteEdge_not_3colorable (g : SimpleGraph) (e : Nat × Nat)
    (he : e ∈ g.edges) (hnot : ¬ Has3Coloring (deleteEdge g e)) : ¬ IsFourCritical g := by
  intro hcrit
  exact hnot (hcrit.2.1 e he)

theorem strictly_non_regular_of_deg_lt (g : SimpleGraph) (u v : Fin g.n)
    (hlt : degree g u.val < degree g v.val) :
    ¬ Exists (fun d : Nat => forall w : Fin g.n, degree g w.val = d) := by
  intro hreg
  rcases hreg with ⟨d, hd⟩
  have hu := hd u
  have hv := hd v
  omega

private theorem fin3_val_mem (x : Fin 3) : x.val ∈ ([0, 1, 2] : List Nat) := by
  match x with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp
  | ⟨2, _⟩ => simp
  | ⟨_ + 3, h⟩ => omega

def isAdjNbr (nbrs : NbrMap) (u v : Nat) : Bool :=
  (nbrs u).any (fun x => Nat.beq x v)

def isAdjEdge (g : SimpleGraph) (u v : Nat) : Bool :=
  g.edges.any (fun e => (Nat.beq e.1 u && Nat.beq e.2 v) || (Nat.beq e.1 v && Nat.beq e.2 u))

def checkNbrsSubGraph (g : SimpleGraph) (nbrs : NbrMap) : Bool :=
  (List.range g.n).all (fun u =>
    (nbrs u).all (fun v => isAdjEdge g u v))

private theorem nbrs_no_adj_of_proper (g : SimpleGraph) (nbrs : NbrMap)
    (hsub : checkNbrsSubGraph g nbrs = true)
    (c : Nat -> Fin 3) (hc : IsProper3Coloring g c)
    {u v : Nat} (hu : u < g.n) (huv : c u = c v) :
    isAdjNbr nbrs u v = false := by
  cases h : isAdjNbr nbrs u v with
  | false => rfl
  | true =>
    exfalso
    simp only [isAdjNbr, List.any_eq_true, Nat.beq_eq] at h
    rcases h with ⟨x, hx, rfl⟩
    have h1 := List.all_eq_true.mp hsub u (List.mem_range.mpr hu)
    have h2 := List.all_eq_true.mp h1 x hx
    simp only [isAdjEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h2
    rcases h2 with ⟨e, he, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
    · have := hc e he; rw [e1, e2] at this; exact this huv
    · have := hc e he; rw [e1, e2] at this; exact this huv.symm

def permFin3 (a b : Fin 3) (x : Fin 3) : Fin 3 :=
  if x == a then 0 else if x == b then 1 else 2

private theorem permFin3_inj :
    forall a b x y : Fin 3, a ≠ b -> permFin3 a b x = permFin3 a b y -> x = y := by
  decide

private theorem permFin3_a : forall a b : Fin 3, permFin3 a b a = 0 := by
  decide

private theorem permFin3_b : forall a b : Fin 3, a ≠ b -> permFin3 a b b = 1 := by
  decide

private theorem permFin3_c : forall a b c : Fin 3, c ≠ a -> c ≠ b -> permFin3 a b c = 2 := by
  decide

def lookupAssigned (u : Nat) : List (Nat × Nat) -> Nat
  | [] => 99
  | p :: ps => if Nat.beq p.1 u then p.2 else lookupAssigned u ps

private theorem lookupAssigned_of_proper (c : Nat -> Fin 3) :
    forall (u : Nat) (assigned : List (Nat × Nat)),
      (forall p, p ∈ assigned -> p.2 = (c p.1).val) ->
      lookupAssigned u assigned = 99 ∨ lookupAssigned u assigned = (c u).val := by
  intro u assigned
  induction assigned with
  | nil => intro _; exact Or.inl rfl
  | cons p ps ih =>
    intro ha
    simp only [lookupAssigned]
    cases h : Nat.beq p.1 u with
    | true =>
      have heq : p.1 = u := Nat.beq_eq.mp h
      have hp := ha p (by simp)
      rw [heq] at hp
      simp [hp]
    | false =>
      simp
      exact ih (fun q hq => ha q (by simp [hq]))

def isColorCompat (nbrs : NbrMap) (v col : Nat) (assigned : List (Nat × Nat)) : Bool :=
  (nbrs v).all (fun u => !(Nat.beq (lookupAssigned u assigned) col))

def hasAvailColor (nbrs : NbrMap) (u : Nat) (assigned : List (Nat × Nat)) : Bool :=
  ([0, 1, 2] : List Nat).any (fun c => isColorCompat nbrs u c assigned)

def checkOrder3Color (nbrs : NbrMap) : List Nat -> List (Nat × Nat) -> Bool
  | [], _ => true
  | v :: vs, assigned =>
    ([0, 1, 2] : List Nat).any (fun col =>
      isColorCompat nbrs v col assigned &&
      checkOrder3Color nbrs vs ((v, col) :: assigned))

def checkOrder3ColorFC (nbrs : NbrMap) : List Nat -> List (Nat × Nat) -> Bool
  | [], _ => true
  | v :: vs, assigned =>
    ([0, 1, 2] : List Nat).any (fun col =>
      isColorCompat nbrs v col assigned &&
      vs.all (fun u => !(isAdjNbr nbrs v u) || hasAvailColor nbrs u ((v, col) :: assigned)) &&
      checkOrder3ColorFC nbrs vs ((v, col) :: assigned))

private def stepChoice (acc : Bool × Nat) (cond : Bool) (sub : Unit -> Bool × Nat) : Bool × Nat :=
  if acc.1 then acc
  else if cond then
    let r := sub ()
    (r.1, acc.2 + r.2)
  else acc

def evalOrder3ColorNodes (nbrs : NbrMap) : List Nat -> List (Nat × Nat) -> Bool × Nat
  | [], _ => (true, 1)
  | v :: vs, assigned =>
    let a0 := stepChoice (false, 1) (isColorCompat nbrs v 0 assigned)
                (fun _ => evalOrder3ColorNodes nbrs vs ((v, 0) :: assigned))
    let a1 := stepChoice a0 (isColorCompat nbrs v 1 assigned)
                (fun _ => evalOrder3ColorNodes nbrs vs ((v, 1) :: assigned))
    stepChoice a1 (isColorCompat nbrs v 2 assigned)
      (fun _ => evalOrder3ColorNodes nbrs vs ((v, 2) :: assigned))

def evalOrder3ColorFCNodes (nbrs : NbrMap) : List Nat -> List (Nat × Nat) -> Bool × Nat
  | [], _ => (true, 1)
  | v :: vs, assigned =>
    let p (c : Nat) : Bool :=
      isColorCompat nbrs v c assigned &&
      vs.all (fun u => !(isAdjNbr nbrs v u) || hasAvailColor nbrs u ((v, c) :: assigned))
    let a0 := stepChoice (false, 1) (p 0)
                (fun _ => evalOrder3ColorFCNodes nbrs vs ((v, 0) :: assigned))
    let a1 := stepChoice a0 (p 1)
                (fun _ => evalOrder3ColorFCNodes nbrs vs ((v, 1) :: assigned))
    stepChoice a1 (p 2)
      (fun _ => evalOrder3ColorFCNodes nbrs vs ((v, 2) :: assigned))

private theorem stepChoice_fst (acc : Bool × Nat) (cond : Bool) (sub : Unit -> Bool × Nat) :
    (stepChoice acc cond sub).1 = (acc.1 || (cond && (sub ()).1)) := by
  cases acc with
  | mk b n =>
    cases b <;> cases cond <;> simp [stepChoice]

private theorem stepChoice_snd_le (accFC accBT : Bool × Nat) (cFC cBT : Bool)
    (subFC subBT : Unit -> Bool × Nat)
    (hacc1 : accFC.1 = false) (hbt1 : accBT.1 = false)
    (hle_acc : accFC.2 ≤ accBT.2)
    (himp : cFC = true -> cBT = true)
    (hsub_bt : cBT = true -> (subBT ()).1 = false)
    (hsub_fc : cFC = true -> (subFC ()).1 = false)
    (hle_sub : cBT = true -> (subFC ()).2 ≤ (subBT ()).2) :
    (stepChoice accFC cFC subFC).1 = false ∧
    (stepChoice accBT cBT subBT).1 = false ∧
    (stepChoice accFC cFC subFC).2 ≤ (stepChoice accBT cBT subBT).2 := by
  rcases accFC with ⟨b1, n1⟩
  rcases accBT with ⟨b2, n2⟩
  simp only at hacc1 hbt1 hle_acc
  subst hacc1; subst hbt1
  cases hc1 : cFC with
  | false =>
    cases hc2 : cBT with
    | false => simp [stepChoice, hle_acc]
    | true =>
      have hs2 := hsub_bt hc2
      simp [stepChoice, hs2]
      omega
  | true =>
    have hc2 : cBT = true := himp hc1
    have hs2 := hsub_bt hc2
    have hs1 := hsub_fc hc1
    have hls := hle_sub hc2
    simp [stepChoice, hc2, hs1, hs2]
    omega

theorem evalOrder3ColorNodes_fst_eq (nbrs : NbrMap) :
    forall (order : List Nat) (assigned : List (Nat × Nat)),
      (evalOrder3ColorNodes nbrs order assigned).1 = checkOrder3Color nbrs order assigned := by
  intro order
  induction order with
  | nil => intro _; rfl
  | cons v vs ih =>
    intro assigned
    simp only [evalOrder3ColorNodes, checkOrder3Color, stepChoice_fst, List.any,
      Bool.false_or, Bool.or_false, Bool.or_assoc, ih]

theorem evalOrder3ColorFCNodes_fst_eq (nbrs : NbrMap) :
    forall (order : List Nat) (assigned : List (Nat × Nat)),
      (evalOrder3ColorFCNodes nbrs order assigned).1 = checkOrder3ColorFC nbrs order assigned := by
  intro order
  induction order with
  | nil => intro _; rfl
  | cons v vs ih =>
    intro assigned
    simp only [evalOrder3ColorFCNodes, checkOrder3ColorFC, stepChoice_fst, List.any,
      Bool.false_or, Bool.or_false, Bool.or_assoc, ih]

theorem checkOrder3ColorFC_imp_bt (nbrs : NbrMap) :
    forall (order : List Nat) (assigned : List (Nat × Nat)),
      checkOrder3ColorFC nbrs order assigned = true -> checkOrder3Color nbrs order assigned = true := by
  intro order
  induction order with
  | nil => intro _ _; rfl
  | cons v vs ih =>
    intro assigned hfc
    simp only [checkOrder3ColorFC, List.any_eq_true, Bool.and_eq_true] at hfc
    rcases hfc with ⟨col, hmem, ⟨hcomp, _⟩, hsub⟩
    simp only [checkOrder3Color, List.any_eq_true, Bool.and_eq_true]
    exact ⟨col, hmem, hcomp, ih ((v, col) :: assigned) hsub⟩

theorem evalOrder3ColorFCNodes_le_btNodes (nbrs : NbrMap) :
    forall (order : List Nat) (assigned : List (Nat × Nat)),
      checkOrder3Color nbrs order assigned = false ->
      (evalOrder3ColorFCNodes nbrs order assigned).2 ≤ (evalOrder3ColorNodes nbrs order assigned).2 := by
  intro order
  induction order with
  | nil => intro _ h; cases h
  | cons v vs ih =>
    intro assigned hbt
    have hcol : forall col, col ∈ ([0, 1, 2] : List Nat) ->
        isColorCompat nbrs v col assigned = true ->
        (evalOrder3ColorNodes nbrs vs ((v, col) :: assigned)).1 = false ∧
        (evalOrder3ColorFCNodes nbrs vs ((v, col) :: assigned)).1 = false ∧
        (evalOrder3ColorFCNodes nbrs vs ((v, col) :: assigned)).2 ≤
          (evalOrder3ColorNodes nbrs vs ((v, col) :: assigned)).2 := by
      intro col hcm hcp
      have hsub : checkOrder3Color nbrs vs ((v, col) :: assigned) = false := by
        cases hs : checkOrder3Color nbrs vs ((v, col) :: assigned) with
        | false => rfl
        | true =>
          have hany : checkOrder3Color nbrs (v :: vs) assigned = true := by
            simp only [checkOrder3Color, List.any_eq_true, Bool.and_eq_true]
            exact ⟨col, hcm, hcp, hs⟩
          rw [hany] at hbt; cases hbt
      have he1 : (evalOrder3ColorNodes nbrs vs ((v, col) :: assigned)).1 = false := by
        rw [evalOrder3ColorNodes_fst_eq]; exact hsub
      have he2 : (evalOrder3ColorFCNodes nbrs vs ((v, col) :: assigned)).1 = false := by
        rw [evalOrder3ColorFCNodes_fst_eq]
        cases hs2 : checkOrder3ColorFC nbrs vs ((v, col) :: assigned) with
        | false => rfl
        | true => rw [checkOrder3ColorFC_imp_bt nbrs vs _ hs2] at hsub; cases hsub
      exact ⟨he1, he2, ih ((v, col) :: assigned) hsub⟩
    simp only [evalOrder3ColorFCNodes, evalOrder3ColorNodes]
    have s0 := stepChoice_snd_le (false, 1) (false, 1)
      (isColorCompat nbrs v 0 assigned && vs.all (fun u => !(isAdjNbr nbrs v u) || hasAvailColor nbrs u ((v, 0) :: assigned)))
      (isColorCompat nbrs v 0 assigned)
      (fun _ => evalOrder3ColorFCNodes nbrs vs ((v, 0) :: assigned))
      (fun _ => evalOrder3ColorNodes nbrs vs ((v, 0) :: assigned))
      rfl rfl (Nat.le_refl 1)
      (fun h => (Bool.and_eq_true _ _).mp h |>.1)
      (fun h => (hcol 0 (by simp) h).1)
      (fun h => (hcol 0 (by simp) ((Bool.and_eq_true _ _).mp h |>.1)).2.1)
      (fun h => (hcol 0 (by simp) h).2.2)
    have s1 := stepChoice_snd_le _ _
      (isColorCompat nbrs v 1 assigned && vs.all (fun u => !(isAdjNbr nbrs v u) || hasAvailColor nbrs u ((v, 1) :: assigned)))
      (isColorCompat nbrs v 1 assigned)
      (fun _ => evalOrder3ColorFCNodes nbrs vs ((v, 1) :: assigned))
      (fun _ => evalOrder3ColorNodes nbrs vs ((v, 1) :: assigned))
      s0.1 s0.2.1 s0.2.2
      (fun h => (Bool.and_eq_true _ _).mp h |>.1)
      (fun h => (hcol 1 (by simp) h).1)
      (fun h => (hcol 1 (by simp) ((Bool.and_eq_true _ _).mp h |>.1)).2.1)
      (fun h => (hcol 1 (by simp) h).2.2)
    have s2 := stepChoice_snd_le _ _
      (isColorCompat nbrs v 2 assigned && vs.all (fun u => !(isAdjNbr nbrs v u) || hasAvailColor nbrs u ((v, 2) :: assigned)))
      (isColorCompat nbrs v 2 assigned)
      (fun _ => evalOrder3ColorFCNodes nbrs vs ((v, 2) :: assigned))
      (fun _ => evalOrder3ColorNodes nbrs vs ((v, 2) :: assigned))
      s1.1 s1.2.1 s1.2.2
      (fun h => (Bool.and_eq_true _ _).mp h |>.1)
      (fun h => (hcol 2 (by simp) h).1)
      (fun h => (hcol 2 (by simp) ((Bool.and_eq_true _ _).mp h |>.1)).2.1)
      (fun h => (hcol 2 (by simp) h).2.2)
    exact s2.2.2

private theorem isColorCompat_of_proper (g : SimpleGraph) (nbrs : NbrMap)
    (hsub : checkNbrsSubGraph g nbrs = true)
    (c : Nat -> Fin 3) (hc : IsProper3Coloring g c)
    (u : Nat) (hu : u < g.n) (assigned : List (Nat × Nat))
    (hassign : forall p, p ∈ assigned -> p.2 = (c p.1).val) :
    isColorCompat nbrs u (c u).val assigned = true := by
  simp only [isColorCompat, List.all_eq_true, Bool.not_eq_true']
  intro w hw
  cases hbeq : Nat.beq (lookupAssigned w assigned) (c u).val with
  | false => rfl
  | true =>
    exfalso
    have heq : lookupAssigned w assigned = (c u).val := Nat.beq_eq.mp hbeq
    rcases lookupAssigned_of_proper c w assigned hassign with h99 | hcw
    · rw [h99] at heq
      have hlt : (c u).val < 3 := (c u).isLt
      omega
    · rw [hcw] at heq
      have hceq : c u = c w := Fin.ext heq.symm
      have hadj : isAdjNbr nbrs u w = true := by
        simp only [isAdjNbr, List.any_eq_true, Nat.beq_eq]
        exact ⟨w, hw, rfl⟩
      have hfalse := nbrs_no_adj_of_proper g nbrs hsub c hc hu hceq
      rw [hadj] at hfalse; cases hfalse

private theorem checkOrder3Color_complete (g : SimpleGraph) (nbrs : NbrMap)
    (hsub : checkNbrsSubGraph g nbrs = true)
    (c : Nat -> Fin 3) (hc : IsProper3Coloring g c) :
    forall (order : List Nat) (assigned : List (Nat × Nat)),
      (forall x, x ∈ order -> x < g.n) ->
      (forall p, p ∈ assigned -> p.2 = (c p.1).val) ->
      checkOrder3Color nbrs order assigned = true := by
  intro order
  induction order with
  | nil => intro _ _ _; rfl
  | cons v vs ih =>
    intro assigned hord hassign
    have hv : v < g.n := hord v (by simp)
    have hvs : forall x, x ∈ vs -> x < g.n := fun x hx => hord x (by simp [hx])
    simp only [checkOrder3Color, List.any_eq_true, Bool.and_eq_true]
    refine ⟨(c v).val, fin3_val_mem (c v), isColorCompat_of_proper g nbrs hsub c hc v hv assigned hassign, ?_⟩
    apply ih _ hvs
    intro p hp; simp only [List.mem_cons] at hp; rcases hp with rfl | hp
    · rfl
    · exact hassign p hp

private theorem checkOrder3ColorFC_complete (g : SimpleGraph) (nbrs : NbrMap)
    (hsub : checkNbrsSubGraph g nbrs = true)
    (c : Nat -> Fin 3) (hc : IsProper3Coloring g c) :
    forall (order : List Nat) (assigned : List (Nat × Nat)),
      (forall x, x ∈ order -> x < g.n) ->
      (forall p, p ∈ assigned -> p.2 = (c p.1).val) ->
      checkOrder3ColorFC nbrs order assigned = true := by
  intro order
  induction order with
  | nil => intro _ _ _; rfl
  | cons v vs ih =>
    intro assigned hord hassign
    have hv : v < g.n := hord v (by simp)
    have hvs : forall x, x ∈ vs -> x < g.n := fun x hx => hord x (by simp [hx])
    have hna : forall p, p ∈ ((v, (c v).val) :: assigned) -> p.2 = (c p.1).val := by
      intro p hp; simp only [List.mem_cons] at hp; rcases hp with rfl | hp
      · rfl
      · exact hassign p hp
    simp only [checkOrder3ColorFC, List.any_eq_true, Bool.and_eq_true]
    refine ⟨(c v).val, fin3_val_mem (c v),
      ⟨isColorCompat_of_proper g nbrs hsub c hc v hv assigned hassign, ?_⟩, ih _ hvs hna⟩
    apply List.all_eq_true.mpr
    intro u hu
    cases isAdjNbr nbrs v u with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_or, hasAvailColor, List.any_eq_true]
      exact ⟨(c u).val, fin3_val_mem (c u), isColorCompat_of_proper g nbrs hsub c hc u (hvs u hu) _ hna⟩

def checkEdgeBounds (g : SimpleGraph) (u v : Nat) (order : List Nat) : Bool :=
  g.edges.any (fun e => e == (u, v)) && order.all (fun x => decide (x < g.n))

theorem not_has3Coloring_of_backtrack (g : SimpleGraph) (nbrs : NbrMap) (u v : Nat)
    (order : List Nat)
    (hsub : checkNbrsSubGraph g nbrs = true)
    (hbnd : checkEdgeBounds g u v order = true)
    (hrefute : checkOrder3Color nbrs order [(v, 1), (u, 0)] = false) :
    ¬ Has3Coloring g := by
  intro ⟨c, hc⟩
  simp only [checkEdgeBounds, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hbnd
  rcases hbnd with ⟨⟨_, he, rfl⟩, hord_b⟩
  have hord : forall x, x ∈ order -> x < g.n := fun x hx =>
    of_decide_eq_true (List.all_eq_true.mp hord_b x hx)
  have huv : c u ≠ c v := hc (u, v) he
  let c' : Nat -> Fin 3 := fun x => permFin3 (c u) (c v) (c x)
  have hc' : IsProper3Coloring g c' := by
    intro e he' heq
    exact hc e he' (permFin3_inj (c u) (c v) (c e.1) (c e.2) huv heq)
  have htrue := checkOrder3Color_complete g nbrs hsub c' hc' order [(v, 1), (u, 0)] hord (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (congrArg Fin.val (permFin3_b (c u) (c v) huv)).symm
    · exact (congrArg Fin.val (permFin3_a (c u) (c v))).symm)
  rw [hrefute] at htrue; cases htrue

theorem not_has3Coloring_of_fc_backtrack (g : SimpleGraph) (nbrs : NbrMap) (u v : Nat)
    (order : List Nat)
    (hsub : checkNbrsSubGraph g nbrs = true)
    (hbnd : checkEdgeBounds g u v order = true)
    (hrefute : checkOrder3ColorFC nbrs order [(v, 1), (u, 0)] = false) :
    ¬ Has3Coloring g := by
  intro ⟨c, hc⟩
  simp only [checkEdgeBounds, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hbnd
  rcases hbnd with ⟨⟨_, he, rfl⟩, hord_b⟩
  have hord : forall x, x ∈ order -> x < g.n := fun x hx =>
    of_decide_eq_true (List.all_eq_true.mp hord_b x hx)
  have huv : c u ≠ c v := hc (u, v) he
  let c' : Nat -> Fin 3 := fun x => permFin3 (c u) (c v) (c x)
  have hc' : IsProper3Coloring g c' := by
    intro e he' heq
    exact hc e he' (permFin3_inj (c u) (c v) (c e.1) (c e.2) huv heq)
  have htrue := checkOrder3ColorFC_complete g nbrs hsub c' hc' order [(v, 1), (u, 0)] hord (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (congrArg Fin.val (permFin3_b (c u) (c v) huv)).symm
    · exact (congrArg Fin.val (permFin3_a (c u) (c v))).symm)
  rw [hrefute] at htrue; cases htrue

def checkTriBounds (g : SimpleGraph) (u v w : Nat) (order : List Nat) : Bool :=
  g.edges.any (fun e => e == (u, v)) && g.edges.any (fun e => e == (u, w)) &&
  g.edges.any (fun e => e == (v, w)) && order.all (fun x => decide (x < g.n))

theorem not_has3Coloring_of_triangle_backtrack (g : SimpleGraph) (nbrs : NbrMap) (u v w : Nat)
    (order : List Nat)
    (hsub : checkNbrsSubGraph g nbrs = true)
    (hbnd : checkTriBounds g u v w order = true)
    (hrefute : checkOrder3Color nbrs order [(w, 2), (v, 1), (u, 0)] = false) :
    ¬ Has3Coloring g := by
  intro ⟨c, hc⟩
  simp only [checkTriBounds, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hbnd
  rcases hbnd with ⟨⟨⟨⟨_, huv_e, rfl⟩, ⟨_, huw_e, rfl⟩⟩, ⟨_, hvw_e, rfl⟩⟩, hord_b⟩
  have hord : forall x, x ∈ order -> x < g.n := fun x hx =>
    of_decide_eq_true (List.all_eq_true.mp hord_b x hx)
  have huv : c u ≠ c v := hc (u, v) huv_e
  have hwu : c w ≠ c u := Ne.symm (hc (u, w) huw_e)
  have hwv : c w ≠ c v := Ne.symm (hc (v, w) hvw_e)
  let c' : Nat -> Fin 3 := fun x => permFin3 (c u) (c v) (c x)
  have hc' : IsProper3Coloring g c' := by
    intro e he' heq
    exact hc e he' (permFin3_inj (c u) (c v) (c e.1) (c e.2) huv heq)
  have htrue := checkOrder3Color_complete g nbrs hsub c' hc' order [(w, 2), (v, 1), (u, 0)] hord (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact (congrArg Fin.val (permFin3_c (c u) (c v) (c w) hwu hwv)).symm
    · exact (congrArg Fin.val (permFin3_b (c u) (c v) huv)).symm
    · exact (congrArg Fin.val (permFin3_a (c u) (c v))).symm)
  rw [hrefute] at htrue; cases htrue

theorem not_has3Coloring_of_triangle_fc_backtrack (g : SimpleGraph) (nbrs : NbrMap) (u v w : Nat)
    (order : List Nat)
    (hsub : checkNbrsSubGraph g nbrs = true)
    (hbnd : checkTriBounds g u v w order = true)
    (hrefute : checkOrder3ColorFC nbrs order [(w, 2), (v, 1), (u, 0)] = false) :
    ¬ Has3Coloring g := by
  intro ⟨c, hc⟩
  simp only [checkTriBounds, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hbnd
  rcases hbnd with ⟨⟨⟨⟨_, huv_e, rfl⟩, ⟨_, huw_e, rfl⟩⟩, ⟨_, hvw_e, rfl⟩⟩, hord_b⟩
  have hord : forall x, x ∈ order -> x < g.n := fun x hx =>
    of_decide_eq_true (List.all_eq_true.mp hord_b x hx)
  have huv : c u ≠ c v := hc (u, v) huv_e
  have hwu : c w ≠ c u := Ne.symm (hc (u, w) huw_e)
  have hwv : c w ≠ c v := Ne.symm (hc (v, w) hvw_e)
  let c' : Nat -> Fin 3 := fun x => permFin3 (c u) (c v) (c x)
  have hc' : IsProper3Coloring g c' := by
    intro e he' heq
    exact hc e he' (permFin3_inj (c u) (c v) (c e.1) (c e.2) huv heq)
  have htrue := checkOrder3ColorFC_complete g nbrs hsub c' hc' order [(w, 2), (v, 1), (u, 0)] hord (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact (congrArg Fin.val (permFin3_c (c u) (c v) (c w) hwu hwv)).symm
    · exact (congrArg Fin.val (permFin3_b (c u) (c v) huv)).symm
    · exact (congrArg Fin.val (permFin3_a (c u) (c v))).symm)
  rw [hrefute] at htrue; cases htrue

/-! ### Witness `g15TriFreeZ5`: n=15, m=30, 4-regular (4^15), triangle-free Z_5-tricirculant -/
def g15TriFreeZ5 : SimpleGraph :=
  { n := 15, edges := [(0, 5), (0, 6), (0, 8), (0, 10), (1, 6), (1, 7), (1, 9), (1, 11), (2, 5), (2, 7), (2, 8), (2, 12), (3, 6), (3, 8), (3, 9), (3, 13), (4, 5), (4, 7), (4, 9), (4, 14), (5, 11), (6, 12), (7, 13), (8, 14), (9, 10), (10, 11), (10, 14), (11, 12), (12, 13), (13, 14)] }
def g15TriFreeZ5Nbrs : NbrMap
  | 0 => [5, 6, 8, 10]
  | 1 => [6, 7, 9, 11]
  | 2 => [5, 7, 8, 12]
  | 3 => [6, 8, 9, 13]
  | 4 => [5, 7, 9, 14]
  | 5 => [0, 2, 4, 11]
  | 6 => [0, 1, 3, 12]
  | 7 => [1, 2, 4, 13]
  | 8 => [0, 2, 3, 14]
  | 9 => [1, 3, 4, 10]
  | 10 => [0, 9, 11, 14]
  | 11 => [1, 5, 10, 12]
  | 12 => [2, 6, 11, 13]
  | 13 => [3, 7, 12, 14]
  | 14 => [4, 8, 10, 13]
  | _ => []
def g15TriFreeZ5Order : List Nat := [2, 7, 1, 6, 3, 8, 0, 5, 11, 4, 9, 10, 14]
private def tbl_g15TriFreeZ5 : List (List Nat) := [
  [0, 0, 2, 0, 2, 0, 1, 1, 1, 1, 2, 1, 0, 2, 0],
  [0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 0],
  [0, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 1, 0, 2],
  [0, 0, 0, 0, 0, 1, 2, 1, 2, 1, 0, 2, 1, 2, 1],
  [0, 1, 0, 0, 0, 1, 1, 2, 1, 2, 1, 0, 2, 1, 2],
  [0, 1, 0, 1, 2, 1, 2, 1, 2, 0, 1, 0, 1, 2, 0],
  [0, 0, 0, 1, 2, 1, 2, 1, 2, 0, 1, 2, 1, 2, 0],
  [0, 0, 0, 0, 0, 1, 1, 2, 1, 2, 1, 0, 2, 1, 2],
  [0, 2, 1, 0, 2, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0],
  [0, 2, 0, 0, 2, 1, 1, 0, 1, 1, 2, 0, 2, 1, 0],
  [0, 1, 2, 1, 2, 1, 2, 0, 2, 0, 1, 0, 1, 2, 0],
  [0, 0, 0, 0, 0, 1, 1, 2, 1, 2, 1, 2, 0, 1, 2],
  [0, 2, 0, 1, 2, 1, 1, 1, 2, 0, 2, 0, 2, 0, 1],
  [0, 2, 0, 2, 0, 1, 1, 1, 2, 1, 2, 0, 2, 0, 1],
  [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 1, 0, 1, 2, 0],
  [0, 2, 0, 0, 0, 1, 1, 1, 2, 1, 2, 0, 2, 0, 1],
  [0, 1, 2, 0, 1, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0],
  [0, 1, 0, 1, 2, 1, 2, 2, 2, 0, 2, 0, 1, 0, 1],
  [0, 2, 0, 2, 0, 1, 1, 1, 1, 0, 1, 0, 2, 0, 2],
  [0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1, 2, 1, 2, 0],
  [0, 0, 2, 0, 2, 1, 1, 1, 1, 1, 2, 1, 0, 2, 0],
  [0, 2, 0, 0, 0, 1, 1, 1, 2, 1, 2, 0, 1, 2, 1],
  [0, 2, 0, 0, 2, 1, 1, 1, 1, 1, 2, 0, 2, 1, 0],
  [0, 2, 0, 2, 0, 1, 1, 1, 1, 1, 2, 0, 2, 0, 1],
  [0, 2, 0, 2, 0, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2],
  [0, 0, 0, 0, 0, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1],
  [0, 2, 0, 2, 0, 1, 1, 1, 1, 1, 2, 0, 2, 0, 2],
  [0, 0, 0, 0, 0, 1, 1, 2, 1, 2, 1, 2, 2, 1, 2],
  [0, 2, 0, 0, 0, 1, 1, 1, 2, 1, 2, 0, 2, 2, 1],
  [0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1, 2, 1, 2, 2]]

private theorem g15TriFreeZ5_nbrs_sound : checkNbrsSubGraph g15TriFreeZ5 g15TriFreeZ5Nbrs = true := rfl

theorem g15TriFreeZ5_degree_bounds :
    g15TriFreeZ5.n = 15 ∧ g15TriFreeZ5.edges.length = 30 ∧
    (forall v : Fin 15, degree g15TriFreeZ5 v.val = 4) :=
  ⟨rfl, rfl, all_degrees_eq_of_check g15TriFreeZ5 4 rfl⟩

theorem g15TriFreeZ5_node_trace_parity :
    evalOrder3ColorNodes g15TriFreeZ5Nbrs g15TriFreeZ5Order [(13, 1), (12, 0)] = (false, 153) ∧
    evalOrder3ColorFCNodes g15TriFreeZ5Nbrs g15TriFreeZ5Order [(13, 1), (12, 0)] = (false, 103) :=
  ⟨rfl, rfl⟩

theorem g15TriFreeZ5_not_3colorable : ¬ Has3Coloring g15TriFreeZ5 := by
  apply not_has3Coloring_of_backtrack g15TriFreeZ5 g15TriFreeZ5Nbrs 12 13 g15TriFreeZ5Order g15TriFreeZ5_nbrs_sound rfl
  have h := congrArg Prod.fst g15TriFreeZ5_node_trace_parity.1
  rw [evalOrder3ColorNodes_fst_eq] at h; exact h

theorem g15TriFreeZ5_not_3colorable_fc : ¬ Has3Coloring g15TriFreeZ5 := by
  apply not_has3Coloring_of_fc_backtrack g15TriFreeZ5 g15TriFreeZ5Nbrs 12 13 g15TriFreeZ5Order g15TriFreeZ5_nbrs_sound rfl
  have h := congrArg Prod.fst g15TriFreeZ5_node_trace_parity.2
  rw [evalOrder3ColorFCNodes_fst_eq] at h; exact h

theorem g15TriFreeZ5_is_4critical : IsFourCritical g15TriFreeZ5 :=
  four_critical_of_edge_critical_no_isolated g15TriFreeZ5 g15TriFreeZ5_not_3colorable_fc
    (all_edge_deletions_3colorable_of_natTable g15TriFreeZ5 tbl_g15TriFreeZ5 rfl)
    (no_isolated_of_check g15TriFreeZ5 rfl)

/-! ### Witness `g15Reg4`: n=15, m=30, 4-regular (4^15), 5 triangles -/
def g15Reg4 : SimpleGraph :=
  { n := 15, edges := [(0, 1), (0, 2), (0, 8), (0, 10), (1, 2), (1, 7), (1, 12), (2, 3), (2, 14), (3, 4), (3, 8), (3, 11), (4, 6), (4, 11), (4, 12), (5, 6), (5, 8), (5, 10), (5, 14), (6, 7), (6, 9), (7, 12), (7, 13), (8, 12), (9, 10), (9, 11), (9, 13), (10, 14), (11, 13), (13, 14)] }
def g15Reg4Nbrs : NbrMap
  | 0 => [1, 2, 8, 10]
  | 1 => [0, 2, 7, 12]
  | 2 => [0, 1, 3, 14]
  | 3 => [2, 4, 8, 11]
  | 4 => [3, 6, 11, 12]
  | 5 => [6, 8, 10, 14]
  | 6 => [4, 5, 7, 9]
  | 7 => [1, 6, 12, 13]
  | 8 => [0, 3, 5, 12]
  | 9 => [6, 10, 11, 13]
  | 10 => [0, 5, 9, 14]
  | 11 => [3, 4, 9, 13]
  | 12 => [1, 4, 7, 8]
  | 13 => [7, 9, 11, 14]
  | 14 => [2, 5, 10, 13]
  | _ => []
def g15Reg4Order : List Nat := [13, 3, 4, 6, 7, 12, 1, 2, 0, 8, 5, 10, 14]
private def tbl_g15Reg4 : List (List Nat) := [
  [0, 0, 1, 0, 2, 0, 1, 2, 2, 2, 1, 1, 1, 0, 2],
  [0, 1, 0, 1, 2, 0, 1, 2, 2, 2, 1, 0, 0, 1, 2],
  [0, 1, 2, 1, 0, 1, 2, 0, 0, 0, 2, 2, 2, 1, 0],
  [0, 1, 2, 0, 1, 2, 0, 2, 1, 1, 0, 2, 0, 0, 1],
  [0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 2, 2, 1, 2],
  [0, 1, 2, 0, 1, 0, 2, 1, 1, 1, 2, 2, 0, 0, 1],
  [0, 1, 2, 0, 2, 0, 1, 0, 2, 0, 2, 1, 1, 2, 1],
  [0, 1, 2, 2, 0, 0, 1, 0, 1, 0, 2, 1, 2, 2, 1],
  [0, 1, 2, 0, 1, 0, 2, 0, 1, 0, 1, 2, 2, 1, 2],
  [0, 1, 2, 0, 0, 0, 1, 0, 1, 0, 2, 1, 2, 2, 1],
  [0, 1, 2, 1, 0, 2, 1, 0, 1, 0, 1, 2, 2, 1, 0],
  [0, 1, 2, 0, 1, 2, 0, 2, 1, 2, 1, 0, 0, 1, 0],
  [0, 1, 2, 0, 1, 2, 1, 0, 1, 0, 1, 2, 2, 1, 0],
  [0, 1, 2, 0, 1, 0, 2, 0, 1, 0, 2, 1, 2, 2, 1],
  [0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 2, 1, 2, 2, 1],
  [0, 1, 2, 0, 1, 0, 0, 2, 1, 1, 2, 2, 0, 0, 1],
  [0, 1, 2, 0, 1, 1, 2, 0, 1, 0, 2, 2, 2, 1, 0],
  [0, 1, 2, 0, 1, 2, 0, 2, 1, 1, 2, 2, 0, 0, 1],
  [0, 1, 2, 0, 1, 1, 0, 2, 2, 1, 2, 2, 0, 0, 1],
  [0, 1, 2, 0, 1, 0, 2, 2, 1, 1, 2, 2, 0, 0, 1],
  [0, 1, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 0],
  [0, 1, 2, 0, 1, 1, 2, 0, 2, 0, 2, 2, 0, 1, 0],
  [0, 1, 2, 0, 1, 0, 2, 0, 1, 1, 2, 2, 2, 0, 1],
  [0, 1, 2, 0, 1, 1, 2, 0, 2, 0, 2, 2, 2, 1, 0],
  [0, 1, 2, 0, 2, 0, 1, 2, 1, 2, 2, 1, 0, 0, 1],
  [0, 1, 2, 0, 1, 2, 0, 2, 1, 2, 1, 2, 0, 1, 0],
  [0, 1, 2, 0, 1, 1, 0, 2, 2, 1, 2, 2, 0, 1, 0],
  [0, 1, 2, 0, 2, 0, 1, 2, 1, 2, 1, 1, 0, 0, 1],
  [0, 1, 2, 0, 1, 0, 2, 0, 1, 0, 2, 2, 2, 2, 1],
  [0, 1, 2, 0, 1, 1, 0, 2, 2, 1, 2, 2, 0, 0, 0]]

private theorem g15Reg4_nbrs_sound : checkNbrsSubGraph g15Reg4 g15Reg4Nbrs = true := rfl

theorem g15Reg4_degree_bounds :
    g15Reg4.n = 15 ∧ g15Reg4.edges.length = 30 ∧
    (forall v : Fin 15, degree g15Reg4 v.val = 4) :=
  ⟨rfl, rfl, all_degrees_eq_of_check g15Reg4 4 rfl⟩

theorem g15Reg4_node_trace_parity :
    evalOrder3ColorNodes g15Reg4Nbrs g15Reg4Order [(11, 1), (9, 0)] = (false, 68) ∧
    evalOrder3ColorFCNodes g15Reg4Nbrs g15Reg4Order [(11, 1), (9, 0)] = (false, 52) :=
  ⟨rfl, rfl⟩

theorem g15Reg4_not_3colorable : ¬ Has3Coloring g15Reg4 := by
  apply not_has3Coloring_of_backtrack g15Reg4 g15Reg4Nbrs 9 11 g15Reg4Order g15Reg4_nbrs_sound rfl
  have h := congrArg Prod.fst g15Reg4_node_trace_parity.1
  rw [evalOrder3ColorNodes_fst_eq] at h; exact h

theorem g15Reg4_not_3colorable_fc : ¬ Has3Coloring g15Reg4 := by
  apply not_has3Coloring_of_fc_backtrack g15Reg4 g15Reg4Nbrs 9 11 g15Reg4Order g15Reg4_nbrs_sound rfl
  have h := congrArg Prod.fst g15Reg4_node_trace_parity.2
  rw [evalOrder3ColorFCNodes_fst_eq] at h; exact h

theorem g15Reg4_triangle_fc_trace :
    evalOrder3ColorFCNodes g15Reg4Nbrs [3, 4, 6, 7, 12, 1, 2, 0, 8, 5, 10, 14] [(13, 2), (11, 1), (9, 0)] = (false, 51) ∧
    ¬ Has3Coloring g15Reg4 := by
  have ht : evalOrder3ColorFCNodes g15Reg4Nbrs [3, 4, 6, 7, 12, 1, 2, 0, 8, 5, 10, 14] [(13, 2), (11, 1), (9, 0)] = (false, 51) := rfl
  refine ⟨ht, ?_⟩
  apply not_has3Coloring_of_triangle_fc_backtrack g15Reg4 g15Reg4Nbrs 9 11 13 [3, 4, 6, 7, 12, 1, 2, 0, 8, 5, 10, 14] g15Reg4_nbrs_sound rfl
  have h := congrArg Prod.fst ht
  rw [evalOrder3ColorFCNodes_fst_eq] at h; exact h

theorem g15Reg4_is_4critical : IsFourCritical g15Reg4 :=
  four_critical_of_edge_critical_no_isolated g15Reg4 g15Reg4_not_3colorable_fc
    (all_edge_deletions_3colorable_of_natTable g15Reg4 tbl_g15Reg4 rfl)
    (no_isolated_of_check g15Reg4 rfl)

/-! ### Witness `g15NonReg31`: n=15, m=31, non-regular (4^13 5^2), delta=4, Delta=5 -/
def g15NonReg31 : SimpleGraph :=
  { n := 15, edges := [(0, 3), (0, 7), (0, 10), (0, 14), (1, 2), (1, 5), (1, 6), (1, 7), (2, 3), (2, 10), (2, 12), (3, 8), (3, 13), (4, 5), (4, 9), (4, 11), (4, 12), (5, 10), (5, 13), (6, 7), (6, 8), (6, 9), (6, 12), (7, 14), (8, 11), (8, 12), (9, 11), (9, 14), (10, 12), (11, 13), (13, 14)] }
def g15NonReg31Nbrs : NbrMap
  | 0 => [3, 7, 10, 14]
  | 1 => [2, 5, 6, 7]
  | 2 => [1, 3, 10, 12]
  | 3 => [0, 2, 8, 13]
  | 4 => [5, 9, 11, 12]
  | 5 => [1, 4, 10, 13]
  | 6 => [1, 7, 8, 9, 12]
  | 7 => [0, 1, 6, 14]
  | 8 => [3, 6, 11, 12]
  | 9 => [4, 6, 11, 14]
  | 10 => [0, 2, 5, 12]
  | 11 => [4, 8, 9, 13]
  | 12 => [2, 4, 6, 8, 10]
  | 13 => [3, 5, 11, 14]
  | 14 => [0, 7, 9, 13]
  | _ => []
def g15NonReg31Order : List Nat := [7, 12, 8, 2, 10, 0, 3, 14, 5, 13, 4, 9, 11]
private def tbl_g15NonReg31 : List (List Nat) := [
  [0, 0, 2, 0, 1, 2, 2, 1, 1, 0, 1, 2, 0, 1, 2],
  [0, 1, 0, 1, 2, 0, 2, 0, 0, 0, 2, 1, 1, 2, 1],
  [0, 0, 2, 1, 0, 1, 2, 1, 0, 1, 0, 2, 1, 0, 2],
  [0, 1, 0, 1, 2, 0, 0, 2, 2, 1, 2, 0, 1, 2, 0],
  [0, 0, 0, 1, 0, 1, 2, 1, 0, 1, 2, 2, 1, 0, 2],
  [0, 1, 0, 1, 0, 1, 0, 2, 2, 2, 2, 1, 1, 0, 1],
  [0, 1, 0, 1, 0, 2, 1, 2, 0, 2, 1, 1, 2, 0, 1],
  [0, 2, 0, 1, 0, 1, 0, 2, 2, 2, 2, 1, 1, 0, 1],
  [0, 0, 1, 1, 2, 1, 1, 2, 2, 0, 2, 1, 0, 0, 1],
  [0, 0, 2, 1, 0, 1, 2, 1, 0, 1, 2, 2, 1, 0, 2],
  [0, 0, 2, 1, 0, 2, 1, 2, 0, 2, 1, 1, 2, 0, 1],
  [0, 1, 0, 1, 1, 0, 0, 2, 1, 2, 1, 0, 2, 2, 1],
  [0, 2, 0, 1, 2, 0, 0, 1, 2, 1, 2, 0, 1, 1, 2],
  [0, 1, 0, 1, 0, 0, 0, 2, 2, 2, 2, 1, 1, 2, 1],
  [0, 1, 0, 1, 2, 0, 0, 2, 2, 2, 2, 0, 1, 2, 1],
  [0, 0, 2, 1, 1, 2, 1, 2, 2, 0, 1, 1, 0, 0, 1],
  [0, 1, 0, 1, 1, 0, 0, 2, 2, 2, 2, 0, 1, 2, 1],
  [0, 1, 0, 1, 0, 2, 0, 2, 2, 2, 2, 1, 1, 0, 1],
  [0, 0, 2, 1, 1, 2, 1, 2, 2, 2, 1, 0, 0, 2, 1],
  [0, 1, 0, 1, 2, 0, 2, 2, 0, 0, 2, 1, 1, 2, 1],
  [0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 1, 1, 2, 0, 1],
  [0, 1, 0, 1, 2, 0, 0, 2, 2, 0, 2, 1, 1, 2, 1],
  [0, 1, 2, 1, 1, 0, 0, 2, 2, 2, 1, 0, 0, 2, 1],
  [0, 2, 0, 1, 0, 1, 0, 1, 2, 2, 2, 1, 1, 0, 1],
  [0, 2, 0, 1, 0, 1, 0, 1, 2, 1, 2, 2, 1, 0, 2],
  [0, 1, 0, 1, 0, 2, 0, 2, 2, 2, 1, 1, 2, 0, 1],
  [0, 2, 0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 1, 0, 2],
  [0, 1, 0, 1, 2, 0, 0, 2, 2, 1, 2, 0, 1, 2, 1],
  [0, 1, 0, 1, 0, 2, 0, 2, 2, 2, 1, 1, 1, 0, 1],
  [0, 2, 0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 1, 0, 2],
  [0, 2, 0, 1, 2, 0, 0, 1, 2, 1, 2, 0, 1, 2, 2]]

private theorem g15NonReg31_nbrs_sound : checkNbrsSubGraph g15NonReg31 g15NonReg31Nbrs = true := rfl

theorem g15NonReg31_degree_bounds :
    g15NonReg31.n = 15 ∧ g15NonReg31.edges.length = 31 ∧
    (forall v : Fin 15, 4 ≤ degree g15NonReg31 v.val) ∧
    degree g15NonReg31 0 = 4 ∧ degree g15NonReg31 6 = 5 ∧
    ¬ Exists (fun d : Nat => forall w : Fin 15, degree g15NonReg31 w.val = d) :=
  ⟨rfl, rfl, all_degrees_ge_of_check g15NonReg31 4 rfl, rfl, rfl, strictly_non_regular_of_deg_lt g15NonReg31 ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide)⟩

theorem g15NonReg31_node_trace_parity :
    evalOrder3ColorNodes g15NonReg31Nbrs g15NonReg31Order [(6, 1), (1, 0)] = (false, 37) ∧
    evalOrder3ColorFCNodes g15NonReg31Nbrs g15NonReg31Order [(6, 1), (1, 0)] = (false, 29) :=
  ⟨rfl, rfl⟩

theorem g15NonReg31_not_3colorable : ¬ Has3Coloring g15NonReg31 := by
  apply not_has3Coloring_of_backtrack g15NonReg31 g15NonReg31Nbrs 1 6 g15NonReg31Order g15NonReg31_nbrs_sound rfl
  have h := congrArg Prod.fst g15NonReg31_node_trace_parity.1
  rw [evalOrder3ColorNodes_fst_eq] at h; exact h

theorem g15NonReg31_not_3colorable_fc : ¬ Has3Coloring g15NonReg31 := by
  apply not_has3Coloring_of_fc_backtrack g15NonReg31 g15NonReg31Nbrs 1 6 g15NonReg31Order g15NonReg31_nbrs_sound rfl
  have h := congrArg Prod.fst g15NonReg31_node_trace_parity.2
  rw [evalOrder3ColorFCNodes_fst_eq] at h; exact h

theorem g15NonReg31_triangle_fc_trace :
    evalOrder3ColorFCNodes g15NonReg31Nbrs [12, 8, 2, 10, 0, 3, 14, 5, 13, 4, 9, 11] [(7, 2), (6, 1), (1, 0)] = (false, 28) ∧
    ¬ Has3Coloring g15NonReg31 := by
  have ht : evalOrder3ColorFCNodes g15NonReg31Nbrs [12, 8, 2, 10, 0, 3, 14, 5, 13, 4, 9, 11] [(7, 2), (6, 1), (1, 0)] = (false, 28) := rfl
  refine ⟨ht, ?_⟩
  apply not_has3Coloring_of_triangle_fc_backtrack g15NonReg31 g15NonReg31Nbrs 1 6 7 [12, 8, 2, 10, 0, 3, 14, 5, 13, 4, 9, 11] g15NonReg31_nbrs_sound rfl
  have h := congrArg Prod.fst ht
  rw [evalOrder3ColorFCNodes_fst_eq] at h; exact h

theorem g15NonReg31_is_4critical : IsFourCritical g15NonReg31 :=
  four_critical_of_edge_critical_no_isolated g15NonReg31 g15NonReg31_not_3colorable_fc
    (all_edge_deletions_3colorable_of_natTable g15NonReg31 tbl_g15NonReg31 rfl)
    (no_isolated_of_check g15NonReg31 rfl)

/-! ### Witness `g15NonReg32`: n=15, m=32, non-regular (4^11 5^4), delta=4, Delta=5 -/
def g15NonReg32 : SimpleGraph :=
  { n := 15, edges := [(0, 4), (0, 5), (0, 9), (0, 10), (1, 2), (1, 7), (1, 8), (1, 9), (2, 4), (2, 5), (2, 7), (2, 12), (3, 10), (3, 11), (3, 12), (3, 14), (4, 6), (4, 9), (5, 11), (5, 12), (6, 7), (6, 8), (6, 10), (6, 14), (7, 13), (8, 10), (8, 11), (8, 13), (9, 14), (11, 13), (11, 14), (12, 13)] }
def g15NonReg32Nbrs : NbrMap
  | 0 => [4, 5, 9, 10]
  | 1 => [2, 7, 8, 9]
  | 2 => [1, 4, 5, 7, 12]
  | 3 => [10, 11, 12, 14]
  | 4 => [0, 2, 6, 9]
  | 5 => [0, 2, 11, 12]
  | 6 => [4, 7, 8, 10, 14]
  | 7 => [1, 2, 6, 13]
  | 8 => [1, 6, 10, 11, 13]
  | 9 => [0, 1, 4, 14]
  | 10 => [0, 3, 6, 8]
  | 11 => [3, 5, 8, 13, 14]
  | 12 => [2, 3, 5, 13]
  | 13 => [7, 8, 11, 12]
  | 14 => [3, 6, 9, 11]
  | _ => []
def g15NonReg32Order : List Nat := [14, 6, 8, 10, 13, 7, 1, 2, 12, 5, 0, 4, 9]
private def tbl_g15NonReg32 : List (List Nat) := [
  [0, 1, 2, 1, 0, 1, 1, 0, 0, 2, 2, 2, 0, 1, 0],
  [0, 0, 2, 0, 1, 0, 0, 1, 1, 2, 2, 2, 1, 0, 1],
  [0, 1, 0, 0, 1, 2, 0, 2, 2, 0, 1, 1, 1, 0, 2],
  [0, 0, 2, 2, 1, 1, 2, 1, 1, 2, 0, 0, 0, 2, 1],
  [0, 0, 0, 0, 1, 1, 0, 1, 1, 2, 2, 2, 2, 0, 1],
  [0, 1, 0, 2, 1, 2, 2, 1, 0, 2, 1, 1, 1, 2, 0],
  [0, 1, 0, 0, 1, 1, 0, 2, 1, 2, 2, 2, 2, 0, 1],
  [0, 2, 0, 0, 1, 1, 0, 1, 1, 2, 2, 2, 2, 0, 1],
  [0, 0, 1, 2, 1, 2, 0, 2, 2, 2, 1, 0, 0, 1, 1],
  [0, 1, 2, 2, 1, 2, 2, 0, 0, 2, 1, 1, 0, 2, 0],
  [0, 0, 2, 2, 1, 1, 0, 2, 2, 2, 1, 0, 0, 1, 1],
  [0, 0, 2, 0, 1, 1, 0, 1, 1, 2, 2, 2, 2, 0, 1],
  [0, 0, 2, 2, 1, 1, 0, 1, 1, 2, 2, 0, 0, 2, 1],
  [0, 1, 0, 0, 1, 1, 0, 2, 2, 2, 1, 0, 2, 1, 1],
  [0, 1, 0, 2, 1, 1, 0, 2, 2, 2, 1, 0, 2, 1, 1],
  [0, 0, 2, 1, 1, 1, 0, 1, 1, 2, 2, 0, 0, 2, 1],
  [0, 1, 0, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 0],
  [0, 2, 0, 2, 1, 2, 2, 1, 0, 1, 1, 1, 1, 2, 0],
  [0, 1, 2, 2, 1, 1, 2, 0, 0, 2, 1, 1, 0, 2, 0],
  [0, 0, 2, 0, 1, 1, 0, 1, 1, 2, 2, 2, 1, 0, 1],
  [0, 1, 0, 0, 1, 1, 2, 2, 0, 2, 1, 2, 2, 1, 1],
  [0, 1, 0, 0, 1, 1, 0, 2, 0, 2, 1, 2, 2, 1, 1],
  [0, 1, 2, 1, 1, 1, 2, 0, 0, 2, 2, 2, 0, 1, 0],
  [0, 1, 0, 2, 1, 2, 0, 2, 2, 2, 1, 1, 1, 0, 0],
  [0, 0, 2, 2, 1, 1, 0, 1, 2, 2, 1, 0, 0, 1, 1],
  [0, 0, 2, 2, 1, 1, 0, 1, 1, 2, 1, 0, 0, 2, 1],
  [0, 1, 0, 0, 1, 1, 0, 2, 2, 2, 1, 2, 2, 0, 1],
  [0, 0, 2, 2, 1, 1, 0, 1, 2, 2, 1, 0, 0, 2, 1],
  [0, 0, 2, 1, 1, 1, 0, 1, 1, 2, 2, 0, 0, 2, 2],
  [0, 1, 0, 2, 1, 2, 0, 2, 2, 2, 1, 0, 1, 0, 1],
  [0, 1, 0, 0, 1, 2, 0, 2, 2, 2, 1, 1, 1, 0, 1],
  [0, 1, 0, 2, 1, 2, 0, 2, 2, 2, 1, 0, 1, 1, 1]]

private theorem g15NonReg32_nbrs_sound : checkNbrsSubGraph g15NonReg32 g15NonReg32Nbrs = true := rfl

theorem g15NonReg32_degree_bounds :
    g15NonReg32.n = 15 ∧ g15NonReg32.edges.length = 32 ∧
    (forall v : Fin 15, 4 ≤ degree g15NonReg32 v.val) ∧
    degree g15NonReg32 0 = 4 ∧ degree g15NonReg32 2 = 5 ∧
    ¬ Exists (fun d : Nat => forall w : Fin 15, degree g15NonReg32 w.val = d) :=
  ⟨rfl, rfl, all_degrees_ge_of_check g15NonReg32 4 rfl, rfl, rfl, strictly_non_regular_of_deg_lt g15NonReg32 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)⟩

theorem g15NonReg32_node_trace_parity :
    evalOrder3ColorNodes g15NonReg32Nbrs g15NonReg32Order [(11, 1), (3, 0)] = (false, 41) ∧
    evalOrder3ColorFCNodes g15NonReg32Nbrs g15NonReg32Order [(11, 1), (3, 0)] = (false, 32) :=
  ⟨rfl, rfl⟩

theorem g15NonReg32_not_3colorable : ¬ Has3Coloring g15NonReg32 := by
  apply not_has3Coloring_of_backtrack g15NonReg32 g15NonReg32Nbrs 3 11 g15NonReg32Order g15NonReg32_nbrs_sound rfl
  have h := congrArg Prod.fst g15NonReg32_node_trace_parity.1
  rw [evalOrder3ColorNodes_fst_eq] at h; exact h

theorem g15NonReg32_not_3colorable_fc : ¬ Has3Coloring g15NonReg32 := by
  apply not_has3Coloring_of_fc_backtrack g15NonReg32 g15NonReg32Nbrs 3 11 g15NonReg32Order g15NonReg32_nbrs_sound rfl
  have h := congrArg Prod.fst g15NonReg32_node_trace_parity.2
  rw [evalOrder3ColorFCNodes_fst_eq] at h; exact h

theorem g15NonReg32_is_4critical : IsFourCritical g15NonReg32 :=
  four_critical_of_edge_critical_no_isolated g15NonReg32 g15NonReg32_not_3colorable_fc
    (all_edge_deletions_3colorable_of_natTable g15NonReg32 tbl_g15NonReg32 rfl)
    (no_isolated_of_check g15NonReg32 rfl)

/-! ### Witness `g16QuadZ4`: n=16, m=32, 4-regular (4^16), Z_4-quadricirculant (4 triangles) -/
def g16QuadZ4 : SimpleGraph :=
  { n := 16, edges := [(0, 2), (0, 5), (0, 9), (0, 15), (1, 3), (1, 6), (1, 10), (1, 12), (2, 7), (2, 11), (2, 13), (3, 4), (3, 8), (3, 14), (4, 6), (4, 14), (4, 15), (5, 7), (5, 12), (5, 15), (6, 12), (6, 13), (7, 13), (7, 14), (8, 9), (8, 11), (8, 15), (9, 10), (9, 12), (10, 11), (10, 13), (11, 14)] }
def g16QuadZ4Nbrs : NbrMap
  | 0 => [2, 5, 9, 15]
  | 1 => [3, 6, 10, 12]
  | 2 => [0, 7, 11, 13]
  | 3 => [1, 4, 8, 14]
  | 4 => [3, 6, 14, 15]
  | 5 => [0, 7, 12, 15]
  | 6 => [1, 4, 12, 13]
  | 7 => [2, 5, 13, 14]
  | 8 => [3, 9, 11, 15]
  | 9 => [0, 8, 10, 12]
  | 10 => [1, 9, 11, 13]
  | 11 => [2, 8, 10, 14]
  | 12 => [1, 5, 6, 9]
  | 13 => [2, 6, 7, 10]
  | 14 => [3, 4, 7, 11]
  | 15 => [0, 4, 5, 8]
  | _ => []
def g16QuadZ4Order : List Nat := [15, 2, 7, 13, 4, 6, 12, 1, 3, 14, 8, 9, 10, 11]
private def tbl_g16QuadZ4 : List (List Nat) := [
  [0, 1, 0, 2, 0, 1, 2, 2, 0, 1, 0, 2, 0, 1, 1, 2],
  [0, 0, 1, 2, 0, 0, 2, 2, 0, 2, 1, 2, 1, 0, 1, 1],
  [0, 0, 1, 2, 0, 1, 1, 0, 1, 0, 1, 0, 2, 2, 1, 2],
  [0, 2, 1, 0, 2, 1, 1, 0, 1, 2, 0, 2, 0, 2, 1, 0],
  [0, 2, 1, 2, 0, 1, 1, 0, 0, 1, 0, 2, 0, 2, 1, 2],
  [0, 1, 1, 2, 0, 1, 1, 0, 0, 1, 0, 2, 0, 2, 1, 2],
  [0, 0, 1, 2, 0, 1, 1, 0, 0, 1, 0, 2, 2, 2, 1, 2],
  [0, 0, 1, 2, 0, 1, 1, 0, 0, 2, 1, 2, 0, 2, 1, 2],
  [0, 2, 1, 1, 2, 2, 0, 1, 0, 2, 0, 2, 1, 2, 0, 1],
  [0, 2, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 2, 2, 2],
  [0, 1, 1, 2, 0, 1, 2, 0, 0, 1, 0, 2, 0, 1, 1, 2],
  [0, 2, 1, 0, 0, 1, 1, 0, 1, 2, 0, 2, 0, 2, 1, 2],
  [0, 2, 1, 1, 0, 1, 1, 0, 1, 2, 1, 0, 0, 2, 2, 2],
  [0, 2, 1, 1, 0, 1, 1, 0, 0, 1, 0, 2, 0, 2, 1, 2],
  [0, 1, 1, 2, 0, 1, 0, 0, 0, 1, 0, 2, 2, 2, 1, 2],
  [0, 2, 1, 1, 0, 1, 1, 2, 0, 2, 1, 2, 0, 0, 0, 2],
  [0, 2, 1, 0, 2, 1, 1, 0, 1, 2, 0, 2, 0, 2, 1, 2],
  [0, 0, 1, 2, 0, 2, 2, 2, 0, 2, 1, 2, 1, 0, 1, 1],
  [0, 0, 1, 2, 0, 1, 2, 2, 0, 2, 1, 2, 1, 0, 1, 2],
  [0, 2, 1, 1, 2, 1, 1, 2, 0, 2, 1, 2, 0, 0, 0, 1],
  [0, 2, 1, 0, 1, 1, 0, 0, 1, 2, 1, 0, 0, 2, 2, 2],
  [0, 1, 1, 2, 0, 1, 2, 0, 0, 1, 0, 2, 0, 2, 1, 2],
  [0, 1, 1, 2, 1, 1, 0, 2, 0, 1, 0, 2, 2, 2, 0, 2],
  [0, 1, 1, 2, 1, 1, 0, 0, 0, 1, 0, 2, 2, 2, 0, 2],
  [0, 0, 1, 2, 0, 1, 1, 2, 1, 1, 2, 0, 2, 0, 1, 2],
  [0, 2, 1, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 2, 2],
  [0, 2, 1, 0, 2, 2, 0, 0, 1, 2, 0, 2, 1, 2, 1, 1],
  [0, 0, 1, 2, 0, 1, 1, 0, 0, 1, 1, 2, 2, 2, 1, 2],
  [0, 0, 1, 2, 0, 1, 1, 0, 0, 2, 1, 2, 2, 2, 1, 2],
  [0, 0, 1, 2, 0, 1, 1, 2, 0, 1, 2, 2, 2, 0, 1, 2],
  [0, 1, 1, 2, 0, 1, 2, 2, 0, 1, 0, 2, 0, 0, 1, 2],
  [0, 2, 1, 1, 0, 1, 1, 0, 0, 1, 0, 2, 0, 2, 2, 2]]

private theorem g16QuadZ4_nbrs_sound : checkNbrsSubGraph g16QuadZ4 g16QuadZ4Nbrs = true := rfl

theorem g16QuadZ4_degree_bounds :
    g16QuadZ4.n = 16 ∧ g16QuadZ4.edges.length = 32 ∧
    (forall v : Fin 16, degree g16QuadZ4 v.val = 4) :=
  ⟨rfl, rfl, all_degrees_eq_of_check g16QuadZ4 4 rfl⟩

theorem g16QuadZ4_node_trace_parity :
    evalOrder3ColorNodes g16QuadZ4Nbrs g16QuadZ4Order [(5, 1), (0, 0)] = (false, 111) ∧
    evalOrder3ColorFCNodes g16QuadZ4Nbrs g16QuadZ4Order [(5, 1), (0, 0)] = (false, 77) :=
  ⟨rfl, rfl⟩

theorem g16QuadZ4_not_3colorable : ¬ Has3Coloring g16QuadZ4 := by
  apply not_has3Coloring_of_backtrack g16QuadZ4 g16QuadZ4Nbrs 0 5 g16QuadZ4Order g16QuadZ4_nbrs_sound rfl
  have h := congrArg Prod.fst g16QuadZ4_node_trace_parity.1
  rw [evalOrder3ColorNodes_fst_eq] at h; exact h

theorem g16QuadZ4_not_3colorable_fc : ¬ Has3Coloring g16QuadZ4 := by
  apply not_has3Coloring_of_fc_backtrack g16QuadZ4 g16QuadZ4Nbrs 0 5 g16QuadZ4Order g16QuadZ4_nbrs_sound rfl
  have h := congrArg Prod.fst g16QuadZ4_node_trace_parity.2
  rw [evalOrder3ColorFCNodes_fst_eq] at h; exact h

theorem g16QuadZ4_triangle_fc_trace :
    evalOrder3ColorFCNodes g16QuadZ4Nbrs [2, 7, 13, 4, 6, 12, 1, 3, 14, 8, 9, 10, 11] [(15, 2), (5, 1), (0, 0)] = (false, 76) ∧
    ¬ Has3Coloring g16QuadZ4 := by
  have ht : evalOrder3ColorFCNodes g16QuadZ4Nbrs [2, 7, 13, 4, 6, 12, 1, 3, 14, 8, 9, 10, 11] [(15, 2), (5, 1), (0, 0)] = (false, 76) := rfl
  refine ⟨ht, ?_⟩
  apply not_has3Coloring_of_triangle_fc_backtrack g16QuadZ4 g16QuadZ4Nbrs 0 5 15 [2, 7, 13, 4, 6, 12, 1, 3, 14, 8, 9, 10, 11] g16QuadZ4_nbrs_sound rfl
  have h := congrArg Prod.fst ht
  rw [evalOrder3ColorFCNodes_fst_eq] at h; exact h

theorem g16QuadZ4_is_4critical : IsFourCritical g16QuadZ4 :=
  four_critical_of_edge_critical_no_isolated g16QuadZ4 g16QuadZ4_not_3colorable_fc
    (all_edge_deletions_3colorable_of_natTable g16QuadZ4 tbl_g16QuadZ4 rfl)
    (no_isolated_of_check g16QuadZ4 rfl)

/-! ### Witness `g16Reg4Seed`: n=16, m=32, 4-regular (4^16), asymmetric 3-triangle witness -/
def g16Reg4Seed : SimpleGraph :=
  { n := 16, edges := [(0, 3), (0, 4), (0, 9), (0, 13), (1, 3), (1, 5), (1, 6), (1, 7), (2, 8), (2, 10), (2, 12), (2, 15), (3, 8), (3, 12), (4, 10), (4, 11), (4, 14), (5, 7), (5, 13), (5, 14), (6, 9), (6, 11), (6, 13), (7, 8), (7, 9), (8, 14), (9, 12), (10, 11), (10, 12), (11, 15), (13, 15), (14, 15)] }
def g16Reg4SeedNbrs : NbrMap
  | 0 => [3, 4, 9, 13]
  | 1 => [3, 5, 6, 7]
  | 2 => [8, 10, 12, 15]
  | 3 => [0, 1, 8, 12]
  | 4 => [0, 10, 11, 14]
  | 5 => [1, 7, 13, 14]
  | 6 => [1, 9, 11, 13]
  | 7 => [1, 5, 8, 9]
  | 8 => [2, 3, 7, 14]
  | 9 => [0, 6, 7, 12]
  | 10 => [2, 4, 11, 12]
  | 11 => [4, 6, 10, 15]
  | 12 => [2, 3, 9, 10]
  | 13 => [0, 5, 6, 15]
  | 14 => [4, 5, 8, 15]
  | 15 => [2, 11, 13, 14]
  | _ => []
def g16Reg4SeedOrder : List Nat := [11, 0, 2, 12, 3, 8, 9, 6, 1, 7, 5, 13, 14, 15]
private def tbl_g16Reg4Seed : List (List Nat) := [
  [0, 2, 2, 0, 1, 1, 0, 0, 1, 2, 0, 2, 1, 2, 0, 1],
  [0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 2, 1, 0, 1, 1, 0],
  [0, 0, 1, 1, 1, 1, 1, 2, 0, 0, 0, 2, 2, 2, 2, 0],
  [0, 0, 1, 1, 1, 2, 1, 1, 2, 2, 2, 0, 0, 0, 0, 2],
  [0, 1, 1, 1, 1, 0, 0, 2, 0, 1, 0, 2, 2, 1, 2, 0],
  [0, 0, 1, 1, 2, 0, 2, 2, 0, 1, 0, 1, 2, 1, 1, 0],
  [0, 0, 1, 1, 1, 1, 0, 2, 0, 1, 0, 2, 2, 2, 2, 0],
  [0, 0, 1, 1, 1, 2, 2, 0, 2, 1, 2, 0, 0, 1, 0, 2],
  [0, 2, 2, 1, 2, 1, 1, 0, 2, 2, 1, 0, 0, 2, 0, 1],
  [0, 2, 2, 1, 1, 0, 1, 1, 0, 2, 2, 0, 0, 2, 2, 1],
  [0, 2, 0, 1, 1, 1, 1, 0, 2, 2, 2, 0, 0, 2, 0, 1],
  [0, 2, 1, 1, 1, 0, 1, 1, 0, 2, 2, 0, 0, 2, 2, 1],
  [0, 2, 2, 1, 2, 1, 1, 0, 1, 2, 1, 0, 0, 2, 0, 1],
  [0, 2, 2, 1, 1, 0, 0, 1, 0, 2, 0, 2, 1, 1, 2, 0],
  [0, 2, 2, 1, 1, 0, 0, 1, 0, 2, 1, 2, 0, 1, 2, 0],
  [0, 2, 1, 1, 1, 0, 0, 1, 0, 2, 2, 1, 0, 1, 2, 0],
  [0, 2, 2, 1, 2, 0, 1, 1, 0, 2, 1, 0, 0, 2, 2, 1],
  [0, 0, 1, 1, 2, 2, 2, 2, 0, 1, 0, 1, 2, 1, 1, 0],
  [0, 2, 1, 1, 2, 1, 0, 0, 2, 1, 0, 1, 2, 1, 0, 2],
  [0, 2, 1, 1, 2, 1, 0, 0, 2, 1, 0, 1, 2, 2, 1, 0],
  [0, 0, 1, 1, 1, 1, 1, 2, 0, 1, 0, 2, 2, 2, 2, 0],
  [0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0, 2, 2, 0, 1],
  [0, 0, 1, 1, 1, 2, 1, 1, 2, 2, 2, 0, 0, 1, 0, 2],
  [0, 2, 1, 1, 1, 1, 0, 0, 0, 1, 0, 2, 2, 2, 2, 0],
  [0, 0, 1, 1, 1, 2, 2, 1, 2, 1, 2, 0, 0, 1, 0, 2],
  [0, 2, 1, 1, 1, 1, 0, 0, 2, 1, 0, 2, 2, 2, 2, 0],
  [0, 2, 1, 1, 1, 0, 0, 1, 0, 2, 0, 2, 2, 1, 2, 0],
  [0, 2, 1, 1, 1, 0, 0, 1, 0, 2, 2, 2, 0, 1, 2, 0],
  [0, 2, 1, 1, 1, 0, 0, 1, 0, 2, 0, 2, 0, 1, 2, 0],
  [0, 2, 1, 1, 1, 0, 1, 1, 0, 2, 2, 0, 0, 2, 2, 0],
  [0, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 0, 0, 2, 0, 2],
  [0, 2, 1, 1, 1, 1, 0, 0, 2, 1, 0, 2, 2, 2, 0, 0]]

private theorem g16Reg4Seed_nbrs_sound : checkNbrsSubGraph g16Reg4Seed g16Reg4SeedNbrs = true := rfl

theorem g16Reg4Seed_degree_bounds :
    g16Reg4Seed.n = 16 ∧ g16Reg4Seed.edges.length = 32 ∧
    (forall v : Fin 16, degree g16Reg4Seed v.val = 4) :=
  ⟨rfl, rfl, all_degrees_eq_of_check g16Reg4Seed 4 rfl⟩

theorem g16Reg4Seed_node_trace_parity :
    evalOrder3ColorNodes g16Reg4SeedNbrs g16Reg4SeedOrder [(10, 1), (4, 0)] = (false, 100) ∧
    evalOrder3ColorFCNodes g16Reg4SeedNbrs g16Reg4SeedOrder [(10, 1), (4, 0)] = (false, 80) :=
  ⟨rfl, rfl⟩

theorem g16Reg4Seed_not_3colorable : ¬ Has3Coloring g16Reg4Seed := by
  apply not_has3Coloring_of_backtrack g16Reg4Seed g16Reg4SeedNbrs 4 10 g16Reg4SeedOrder g16Reg4Seed_nbrs_sound rfl
  have h := congrArg Prod.fst g16Reg4Seed_node_trace_parity.1
  rw [evalOrder3ColorNodes_fst_eq] at h; exact h

theorem g16Reg4Seed_not_3colorable_fc : ¬ Has3Coloring g16Reg4Seed := by
  apply not_has3Coloring_of_fc_backtrack g16Reg4Seed g16Reg4SeedNbrs 4 10 g16Reg4SeedOrder g16Reg4Seed_nbrs_sound rfl
  have h := congrArg Prod.fst g16Reg4Seed_node_trace_parity.2
  rw [evalOrder3ColorFCNodes_fst_eq] at h; exact h

theorem g16Reg4Seed_is_4critical : IsFourCritical g16Reg4Seed :=
  four_critical_of_edge_critical_no_isolated g16Reg4Seed g16Reg4Seed_not_3colorable_fc
    (all_edge_deletions_3colorable_of_natTable g16Reg4Seed tbl_g16Reg4Seed rfl)
    (no_isolated_of_check g16Reg4Seed rfl)

/-! ### Witness `g16NonReg33`: n=16, m=33, non-regular (4^14 5^2), delta=4, Delta=5 -/
def g16NonReg33 : SimpleGraph :=
  { n := 16, edges := [(0, 1), (0, 4), (0, 5), (0, 10), (1, 3), (1, 13), (1, 15), (2, 3), (2, 5), (2, 10), (2, 14), (3, 9), (3, 11), (4, 7), (4, 8), (4, 12), (4, 13), (5, 7), (5, 11), (6, 8), (6, 9), (6, 14), (6, 15), (7, 14), (7, 15), (8, 9), (8, 11), (9, 10), (9, 12), (10, 15), (11, 13), (12, 13), (12, 14)] }
def g16NonReg33Nbrs : NbrMap
  | 0 => [1, 4, 5, 10]
  | 1 => [0, 3, 13, 15]
  | 2 => [3, 5, 10, 14]
  | 3 => [1, 2, 9, 11]
  | 4 => [0, 7, 8, 12, 13]
  | 5 => [0, 2, 7, 11]
  | 6 => [8, 9, 14, 15]
  | 7 => [4, 5, 14, 15]
  | 8 => [4, 6, 9, 11]
  | 9 => [3, 6, 8, 10, 12]
  | 10 => [0, 2, 9, 15]
  | 11 => [3, 5, 8, 13]
  | 12 => [4, 9, 13, 14]
  | 13 => [1, 4, 11, 12]
  | 14 => [2, 6, 7, 12]
  | 15 => [1, 6, 7, 10]
  | _ => []
def g16NonReg33Order : List Nat := [4, 9, 8, 6, 12, 13, 1, 15, 3, 11, 2, 5, 7, 14]
private def tbl_g16NonReg33 : List (List Nat) := [
  [0, 0, 0, 2, 1, 1, 0, 0, 2, 1, 2, 0, 0, 2, 1, 1],
  [0, 1, 0, 2, 0, 2, 1, 1, 2, 0, 1, 0, 1, 2, 2, 0],
  [0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 2, 1, 2, 0, 0, 0],
  [0, 1, 1, 0, 1, 2, 0, 0, 2, 1, 0, 1, 0, 2, 2, 2],
  [0, 1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 2, 1, 0, 2, 2],
  [0, 1, 2, 0, 2, 1, 0, 0, 1, 2, 1, 2, 0, 1, 1, 2],
  [0, 1, 1, 0, 1, 2, 0, 0, 2, 1, 2, 1, 0, 2, 2, 1],
  [0, 1, 0, 0, 1, 1, 2, 2, 0, 1, 2, 2, 2, 0, 1, 0],
  [0, 1, 1, 0, 1, 1, 2, 2, 0, 1, 2, 2, 2, 0, 0, 0],
  [0, 1, 1, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0, 2, 2, 2],
  [0, 1, 2, 0, 2, 1, 0, 0, 1, 2, 1, 2, 1, 0, 2, 2],
  [0, 1, 0, 2, 1, 2, 1, 0, 0, 2, 1, 1, 0, 2, 2, 2],
  [0, 1, 0, 2, 1, 1, 2, 2, 0, 1, 2, 2, 2, 0, 1, 0],
  [0, 1, 1, 0, 1, 2, 2, 1, 0, 1, 2, 1, 2, 0, 0, 0],
  [0, 1, 0, 2, 2, 2, 1, 0, 2, 0, 1, 1, 1, 0, 2, 2],
  [0, 1, 1, 0, 2, 2, 2, 1, 0, 1, 2, 1, 2, 0, 0, 0],
  [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 2, 0, 1, 2, 0, 0],
  [0, 1, 1, 0, 1, 2, 2, 2, 0, 1, 2, 1, 2, 0, 0, 0],
  [0, 1, 0, 2, 1, 1, 2, 2, 0, 1, 2, 1, 0, 2, 1, 0],
  [0, 1, 0, 2, 1, 1, 2, 2, 2, 1, 2, 0, 0, 2, 1, 0],
  [0, 1, 0, 2, 1, 2, 0, 0, 2, 0, 1, 1, 2, 0, 1, 2],
  [0, 1, 0, 2, 1, 2, 1, 0, 2, 0, 1, 1, 2, 0, 1, 2],
  [0, 1, 0, 2, 1, 1, 0, 2, 2, 1, 2, 0, 0, 2, 1, 0],
  [0, 1, 2, 0, 2, 1, 1, 0, 0, 2, 1, 2, 1, 0, 0, 2],
  [0, 1, 0, 2, 1, 2, 2, 0, 0, 1, 2, 1, 0, 2, 1, 0],
  [0, 1, 0, 2, 2, 2, 1, 0, 0, 0, 1, 1, 1, 0, 2, 2],
  [0, 1, 0, 2, 1, 1, 2, 2, 0, 1, 2, 0, 0, 2, 1, 0],
  [0, 1, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1, 0, 0, 0],
  [0, 1, 1, 0, 2, 2, 2, 1, 0, 1, 2, 1, 1, 0, 0, 0],
  [0, 1, 1, 0, 1, 2, 0, 0, 2, 1, 2, 1, 0, 2, 2, 2],
  [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 2, 0, 1, 0, 0, 0],
  [0, 1, 2, 0, 2, 1, 0, 0, 1, 2, 1, 2, 0, 0, 1, 2],
  [0, 1, 2, 0, 2, 1, 0, 0, 1, 2, 1, 2, 1, 0, 1, 2]]

private theorem g16NonReg33_nbrs_sound : checkNbrsSubGraph g16NonReg33 g16NonReg33Nbrs = true := rfl

theorem g16NonReg33_degree_bounds :
    g16NonReg33.n = 16 ∧ g16NonReg33.edges.length = 33 ∧
    (forall v : Fin 16, 4 ≤ degree g16NonReg33 v.val) ∧
    degree g16NonReg33 0 = 4 ∧ degree g16NonReg33 4 = 5 ∧
    ¬ Exists (fun d : Nat => forall w : Fin 16, degree g16NonReg33 w.val = d) :=
  ⟨rfl, rfl, all_degrees_ge_of_check g16NonReg33 4 rfl, rfl, rfl, strictly_non_regular_of_deg_lt g16NonReg33 ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)⟩

theorem g16NonReg33_node_trace_parity :
    evalOrder3ColorNodes g16NonReg33Nbrs g16NonReg33Order [(10, 1), (0, 0)] = (false, 117) ∧
    evalOrder3ColorFCNodes g16NonReg33Nbrs g16NonReg33Order [(10, 1), (0, 0)] = (false, 87) :=
  ⟨rfl, rfl⟩

theorem g16NonReg33_not_3colorable : ¬ Has3Coloring g16NonReg33 := by
  apply not_has3Coloring_of_backtrack g16NonReg33 g16NonReg33Nbrs 0 10 g16NonReg33Order g16NonReg33_nbrs_sound rfl
  have h := congrArg Prod.fst g16NonReg33_node_trace_parity.1
  rw [evalOrder3ColorNodes_fst_eq] at h; exact h

theorem g16NonReg33_not_3colorable_fc : ¬ Has3Coloring g16NonReg33 := by
  apply not_has3Coloring_of_fc_backtrack g16NonReg33 g16NonReg33Nbrs 0 10 g16NonReg33Order g16NonReg33_nbrs_sound rfl
  have h := congrArg Prod.fst g16NonReg33_node_trace_parity.2
  rw [evalOrder3ColorFCNodes_fst_eq] at h; exact h

theorem g16NonReg33_is_4critical : IsFourCritical g16NonReg33 :=
  four_critical_of_edge_critical_no_isolated g16NonReg33 g16NonReg33_not_3colorable_fc
    (all_edge_deletions_3colorable_of_natTable g16NonReg33 tbl_g16NonReg33 rfl)
    (no_isolated_of_check g16NonReg33 rfl)

/-! ### Witness `g16NonReg34`: n=16, m=34, non-regular (4^13 5^2 6^1), delta=4, Delta=6 -/
def g16NonReg34 : SimpleGraph :=
  { n := 16, edges := [(0, 3), (0, 4), (0, 9), (0, 10), (1, 4), (1, 6), (1, 7), (1, 14), (2, 7), (2, 9), (2, 13), (2, 15), (3, 5), (3, 9), (3, 12), (4, 5), (4, 8), (5, 6), (5, 8), (6, 7), (6, 13), (7, 8), (7, 10), (7, 15), (8, 12), (9, 11), (9, 13), (10, 11), (10, 12), (11, 12), (11, 14), (11, 15), (13, 14), (14, 15)] }
def g16NonReg34Nbrs : NbrMap
  | 0 => [3, 4, 9, 10]
  | 1 => [4, 6, 7, 14]
  | 2 => [7, 9, 13, 15]
  | 3 => [0, 5, 9, 12]
  | 4 => [0, 1, 5, 8]
  | 5 => [3, 4, 6, 8]
  | 6 => [1, 5, 7, 13]
  | 7 => [1, 2, 6, 8, 10, 15]
  | 8 => [4, 5, 7, 12]
  | 9 => [0, 2, 3, 11, 13]
  | 10 => [0, 7, 11, 12]
  | 11 => [9, 10, 12, 14, 15]
  | 12 => [3, 8, 10, 11]
  | 13 => [2, 6, 9, 14]
  | 14 => [1, 11, 13, 15]
  | 15 => [2, 7, 11, 14]
  | _ => []
def g16NonReg34Order : List Nat := [15, 9, 13, 11, 14, 1, 6, 10, 12, 0, 3, 4, 5, 8]
private def tbl_g16NonReg34 : List (List Nat) := [
  [0, 2, 0, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 2, 1, 2],
  [0, 1, 0, 1, 0, 2, 0, 2, 1, 2, 1, 0, 2, 1, 2, 1],
  [0, 0, 2, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 0],
  [0, 2, 0, 1, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2],
  [0, 1, 0, 1, 1, 2, 0, 2, 0, 2, 1, 0, 2, 1, 2, 1],
  [0, 0, 0, 1, 1, 2, 0, 2, 0, 2, 1, 0, 2, 1, 2, 1],
  [0, 0, 1, 1, 2, 0, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2],
  [0, 0, 0, 1, 1, 0, 2, 1, 2, 2, 2, 1, 0, 1, 0, 2],
  [0, 1, 0, 1, 2, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 1],
  [0, 0, 2, 1, 1, 0, 2, 1, 2, 2, 2, 1, 0, 0, 2, 0],
  [0, 0, 0, 1, 1, 2, 1, 2, 0, 2, 1, 0, 2, 0, 2, 1],
  [0, 0, 0, 1, 1, 0, 2, 1, 2, 2, 2, 1, 0, 1, 2, 0],
  [0, 1, 0, 1, 2, 1, 0, 2, 0, 2, 1, 0, 2, 1, 2, 1],
  [0, 1, 2, 1, 2, 0, 2, 0, 1, 1, 1, 0, 2, 0, 2, 1],
  [0, 2, 1, 1, 1, 0, 1, 0, 2, 2, 2, 0, 1, 0, 1, 2],
  [0, 1, 0, 1, 2, 2, 0, 2, 0, 2, 1, 0, 2, 1, 2, 1],
  [0, 2, 1, 1, 1, 0, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2],
  [0, 2, 0, 1, 1, 0, 0, 1, 2, 2, 2, 1, 0, 1, 0, 2],
  [0, 2, 0, 1, 1, 2, 0, 1, 2, 2, 2, 1, 0, 1, 0, 2],
  [0, 0, 0, 1, 2, 0, 2, 2, 1, 2, 1, 0, 2, 1, 2, 1],
  [0, 0, 0, 1, 1, 2, 1, 2, 0, 2, 1, 0, 2, 1, 2, 1],
  [0, 2, 1, 1, 1, 2, 1, 0, 0, 2, 1, 0, 2, 0, 1, 2],
  [0, 0, 1, 1, 2, 0, 1, 2, 1, 2, 2, 1, 0, 0, 2, 0],
  [0, 0, 1, 1, 1, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2],
  [0, 2, 0, 1, 1, 2, 0, 1, 0, 2, 2, 1, 0, 1, 0, 2],
  [0, 0, 1, 1, 2, 0, 1, 2, 1, 2, 1, 2, 0, 0, 1, 0],
  [0, 2, 1, 1, 1, 0, 1, 0, 2, 2, 2, 1, 0, 2, 0, 2],
  [0, 0, 1, 1, 1, 2, 1, 2, 0, 2, 1, 1, 2, 0, 2, 0],
  [0, 2, 0, 1, 1, 2, 0, 1, 0, 2, 2, 1, 2, 1, 0, 2],
  [0, 2, 1, 1, 1, 0, 1, 0, 2, 2, 1, 0, 0, 0, 1, 2],
  [0, 2, 1, 1, 1, 0, 1, 0, 2, 2, 2, 1, 0, 0, 1, 2],
  [0, 0, 1, 1, 1, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0],
  [0, 2, 1, 1, 1, 0, 1, 0, 2, 2, 2, 1, 0, 0, 0, 2],
  [0, 0, 0, 1, 1, 0, 2, 1, 2, 2, 2, 1, 0, 1, 2, 2]]

private theorem g16NonReg34_nbrs_sound : checkNbrsSubGraph g16NonReg34 g16NonReg34Nbrs = true := rfl

theorem g16NonReg34_degree_bounds :
    g16NonReg34.n = 16 ∧ g16NonReg34.edges.length = 34 ∧
    (forall v : Fin 16, 4 ≤ degree g16NonReg34 v.val) ∧
    degree g16NonReg34 0 = 4 ∧ degree g16NonReg34 7 = 6 ∧
    ¬ Exists (fun d : Nat => forall w : Fin 16, degree g16NonReg34 w.val = d) :=
  ⟨rfl, rfl, all_degrees_ge_of_check g16NonReg34 4 rfl, rfl, rfl, strictly_non_regular_of_deg_lt g16NonReg34 ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide)⟩

theorem g16NonReg34_node_trace_parity :
    evalOrder3ColorNodes g16NonReg34Nbrs g16NonReg34Order [(7, 1), (2, 0)] = (false, 35) ∧
    evalOrder3ColorFCNodes g16NonReg34Nbrs g16NonReg34Order [(7, 1), (2, 0)] = (false, 27) :=
  ⟨rfl, rfl⟩

theorem g16NonReg34_not_3colorable : ¬ Has3Coloring g16NonReg34 := by
  apply not_has3Coloring_of_backtrack g16NonReg34 g16NonReg34Nbrs 2 7 g16NonReg34Order g16NonReg34_nbrs_sound rfl
  have h := congrArg Prod.fst g16NonReg34_node_trace_parity.1
  rw [evalOrder3ColorNodes_fst_eq] at h; exact h

theorem g16NonReg34_not_3colorable_fc : ¬ Has3Coloring g16NonReg34 := by
  apply not_has3Coloring_of_fc_backtrack g16NonReg34 g16NonReg34Nbrs 2 7 g16NonReg34Order g16NonReg34_nbrs_sound rfl
  have h := congrArg Prod.fst g16NonReg34_node_trace_parity.2
  rw [evalOrder3ColorFCNodes_fst_eq] at h; exact h

theorem g16NonReg34_triangle_fc_trace :
    evalOrder3ColorFCNodes g16NonReg34Nbrs [9, 13, 11, 14, 1, 6, 10, 12, 0, 3, 4, 5, 8] [(15, 2), (7, 1), (2, 0)] = (false, 26) ∧
    ¬ Has3Coloring g16NonReg34 := by
  have ht : evalOrder3ColorFCNodes g16NonReg34Nbrs [9, 13, 11, 14, 1, 6, 10, 12, 0, 3, 4, 5, 8] [(15, 2), (7, 1), (2, 0)] = (false, 26) := rfl
  refine ⟨ht, ?_⟩
  apply not_has3Coloring_of_triangle_fc_backtrack g16NonReg34 g16NonReg34Nbrs 2 7 15 [9, 13, 11, 14, 1, 6, 10, 12, 0, 3, 4, 5, 8] g16NonReg34_nbrs_sound rfl
  have h := congrArg Prod.fst ht
  rw [evalOrder3ColorFCNodes_fst_eq] at h; exact h

theorem g16NonReg34_is_4critical : IsFourCritical g16NonReg34 :=
  four_critical_of_edge_critical_no_isolated g16NonReg34 g16NonReg34_not_3colorable_fc
    (all_edge_deletions_3colorable_of_natTable g16NonReg34 tbl_g16NonReg34 rfl)
    (no_isolated_of_check g16NonReg34 rfl)

/-! ### Negative Control `g15NegReg4`: n=15, m=30, 4-regular connected K4-free Z_5-tricirculant that fails 4-criticality at edge (0, 5) -/
def g15NegReg4 : SimpleGraph :=
  { n := 15, edges := [(0, 5), (0, 6), (0, 7), (0, 10), (1, 6), (1, 7), (1, 8), (1, 11), (2, 7), (2, 8), (2, 9), (2, 12), (3, 5), (3, 8), (3, 9), (3, 13), (4, 5), (4, 6), (4, 9), (4, 14), (5, 10), (6, 11), (7, 12), (8, 13), (9, 14), (10, 11), (10, 14), (11, 12), (12, 13), (13, 14)] }
def g15NegReg4Nbrs : NbrMap
  | 0 => [5, 6, 7, 10]
  | 1 => [6, 7, 8, 11]
  | 2 => [7, 8, 9, 12]
  | 3 => [5, 8, 9, 13]
  | 4 => [5, 6, 9, 14]
  | 5 => [0, 3, 4, 10]
  | 6 => [0, 1, 4, 11]
  | 7 => [0, 1, 2, 12]
  | 8 => [1, 2, 3, 13]
  | 9 => [2, 3, 4, 14]
  | 10 => [0, 5, 11, 14]
  | 11 => [1, 6, 10, 12]
  | 12 => [2, 7, 11, 13]
  | 13 => [3, 8, 12, 14]
  | 14 => [4, 9, 10, 13]
  | _ => []
def g15NegReg4DelNbrs : NbrMap
  | 0 => [6, 7, 10]
  | 1 => [6, 7, 8, 11]
  | 2 => [7, 8, 9, 12]
  | 3 => [5, 8, 9, 13]
  | 4 => [5, 6, 9, 14]
  | 5 => [3, 4, 10]
  | 6 => [0, 1, 4, 11]
  | 7 => [0, 1, 2, 12]
  | 8 => [1, 2, 3, 13]
  | 9 => [2, 3, 4, 14]
  | 10 => [0, 5, 11, 14]
  | 11 => [1, 6, 10, 12]
  | 12 => [2, 7, 11, 13]
  | 13 => [3, 8, 12, 14]
  | 14 => [4, 9, 10, 13]
  | _ => []

theorem g15NegReg4_regular_deg4 :
    g15NegReg4.n = 15 ∧ g15NegReg4.edges.length = 30 ∧
    (forall v : Fin 15, degree g15NegReg4 v.val = 4) :=
  ⟨rfl, rfl, all_degrees_eq_of_check g15NegReg4 4 rfl⟩

theorem g15NegReg4_not_3colorable : ¬ Has3Coloring g15NegReg4 :=
  not_has3Coloring_of_fc_backtrack g15NegReg4 g15NegReg4Nbrs 0 5 [10, 3, 4, 6, 9, 14, 11, 1, 7, 2, 12, 8, 13] rfl rfl rfl

theorem g15NegReg4_del_bad_not_3colorable : ¬ Has3Coloring (deleteEdge g15NegReg4 (0, 5)) :=
  not_has3Coloring_of_fc_backtrack (deleteEdge g15NegReg4 (0, 5)) g15NegReg4DelNbrs 0 6 [1, 11, 7, 10, 12, 2, 8, 13, 3, 9, 14, 4, 5] rfl rfl rfl

theorem g15NegReg4_not_4critical : ¬ IsFourCritical g15NegReg4 :=
  not_four_critical_of_deleteEdge_not_3colorable g15NegReg4 (0, 5) (by decide) g15NegReg4_del_bad_not_3colorable

/-! ### Negative Control `g16NegCirc12`: n=16, m=32, 4-regular circulant C_16(1, 2) that fails 4-criticality at edge (0, 2) -/
def g16NegCirc12 : SimpleGraph :=
  { n := 16, edges := [(0, 1), (0, 2), (0, 14), (0, 15), (1, 2), (1, 3), (1, 15), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15)] }
def g16NegCirc12Nbrs : NbrMap
  | 0 => [1, 2, 14, 15]
  | 1 => [0, 2, 3, 15]
  | 2 => [0, 1, 3, 4]
  | 3 => [1, 2, 4, 5]
  | 4 => [2, 3, 5, 6]
  | 5 => [3, 4, 6, 7]
  | 6 => [4, 5, 7, 8]
  | 7 => [5, 6, 8, 9]
  | 8 => [6, 7, 9, 10]
  | 9 => [7, 8, 10, 11]
  | 10 => [8, 9, 11, 12]
  | 11 => [9, 10, 12, 13]
  | 12 => [10, 11, 13, 14]
  | 13 => [11, 12, 14, 15]
  | 14 => [0, 12, 13, 15]
  | 15 => [0, 1, 13, 14]
  | _ => []
def g16NegCirc12DelNbrs : NbrMap
  | 0 => [1, 14, 15]
  | 1 => [0, 2, 3, 15]
  | 2 => [1, 3, 4]
  | 3 => [1, 2, 4, 5]
  | 4 => [2, 3, 5, 6]
  | 5 => [3, 4, 6, 7]
  | 6 => [4, 5, 7, 8]
  | 7 => [5, 6, 8, 9]
  | 8 => [6, 7, 9, 10]
  | 9 => [7, 8, 10, 11]
  | 10 => [8, 9, 11, 12]
  | 11 => [9, 10, 12, 13]
  | 12 => [10, 11, 13, 14]
  | 13 => [11, 12, 14, 15]
  | 14 => [0, 12, 13, 15]
  | 15 => [0, 1, 13, 14]
  | _ => []

theorem g16NegCirc12_regular_deg4 :
    g16NegCirc12.n = 16 ∧ g16NegCirc12.edges.length = 32 ∧
    (forall v : Fin 16, degree g16NegCirc12 v.val = 4) :=
  ⟨rfl, rfl, all_degrees_eq_of_check g16NegCirc12 4 rfl⟩

theorem g16NegCirc12_not_3colorable : ¬ Has3Coloring g16NegCirc12 :=
  not_has3Coloring_of_fc_backtrack g16NegCirc12 g16NegCirc12Nbrs 0 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] rfl rfl rfl

theorem g16NegCirc12_del_bad_not_3colorable : ¬ Has3Coloring (deleteEdge g16NegCirc12 (0, 2)) :=
  not_has3Coloring_of_fc_backtrack (deleteEdge g16NegCirc12 (0, 2)) g16NegCirc12DelNbrs 0 1 [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2] rfl rfl rfl

theorem g16NegCirc12_not_4critical : ¬ IsFourCritical g16NegCirc12 :=
  not_four_critical_of_deleteEdge_not_3colorable g16NegCirc12 (0, 2) (by decide) g16NegCirc12_del_bad_not_3colorable

theorem erdos1032_n15_n16_delta_ge_4_regular_and_nonregular_witnesses :
    (Exists (fun g : SimpleGraph => g.n = 15 ∧ IsFourCritical g ∧
      (forall v : Fin 15, degree g v.val = 4))) ∧
    (Exists (fun g : SimpleGraph => g.n = 15 ∧ IsFourCritical g ∧
      (forall v : Fin 15, 4 ≤ degree g v.val) ∧ 30 < g.edges.length)) ∧
    (Exists (fun g : SimpleGraph => g.n = 16 ∧ IsFourCritical g ∧
      (forall v : Fin 16, degree g v.val = 4))) ∧
    (Exists (fun g : SimpleGraph => g.n = 16 ∧ IsFourCritical g ∧
      (forall v : Fin 16, 4 ≤ degree g v.val) ∧ 32 < g.edges.length)) := by
  refine ⟨⟨g15TriFreeZ5, rfl, g15TriFreeZ5_is_4critical, g15TriFreeZ5_degree_bounds.2.2⟩,
          ⟨g15NonReg31, rfl, g15NonReg31_is_4critical, g15NonReg31_degree_bounds.2.2.1, by decide⟩,
          ⟨g16QuadZ4, rfl, g16QuadZ4_is_4critical, g16QuadZ4_degree_bounds.2.2⟩,
          ⟨g16NonReg34, rfl, g16NonReg34_is_4critical, g16NonReg34_degree_bounds.2.2.1, by decide⟩⟩

end AlpLab.Erdos1032BacktrackN15N16

#print axioms AlpLab.Erdos1032BacktrackN15N16.evalOrder3ColorFCNodes_le_btNodes
#print axioms AlpLab.Erdos1032BacktrackN15N16.not_has3Coloring_of_backtrack
#print axioms AlpLab.Erdos1032BacktrackN15N16.not_has3Coloring_of_fc_backtrack
#print axioms AlpLab.Erdos1032BacktrackN15N16.not_has3Coloring_of_triangle_fc_backtrack
#print axioms AlpLab.Erdos1032BacktrackN15N16.g15TriFreeZ5_is_4critical
#print axioms AlpLab.Erdos1032BacktrackN15N16.g15NonReg31_is_4critical
#print axioms AlpLab.Erdos1032BacktrackN15N16.g16QuadZ4_is_4critical
#print axioms AlpLab.Erdos1032BacktrackN15N16.g16NonReg34_is_4critical
#print axioms AlpLab.Erdos1032BacktrackN15N16.erdos1032_n15_n16_delta_ge_4_regular_and_nonregular_witnesses
