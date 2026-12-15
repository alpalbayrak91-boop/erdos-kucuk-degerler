import Mathlib.Computability.TuringMachine.Computable

/-!
# Complexity Closure Lemmas for `FormalConjecturesForMathlib` and Strengthened Pudlák Theorem

## Scope and Upstream Target
- **Target upstream module**: `FormalConjecturesForMathlib/Computability/Complexity.lean`
  in `google-deepmind/formal-conjectures` (where full kernel-checked proofs are required per
  `CONTRIBUTING.md` and `PROOFS.md`, unlike `FormalConjectures/Paper/` which caps inline proofs
  at 25-50 lines and where PR #9218 is already approved for `exists_of_P_eq_NP`).
- **New proved theorems (standard axioms only, no `sorry`, no `native_decide`):**
  1. `ComplexityTheory.isPolyTime_const` — constant Boolean functions on any `BitstringEncoding`
     type are polynomial-time computable (`O(n + 1)`).
  2. `ComplexityTheory.isPolyTime_not` — Boolean negation preserves `IsPolyTime` (`time + 1`).
  3. `ComplexityTheory.P_closed_compl` — complexity class `P` is closed under complement.
  4. `PudlakFiniteDomain.const_true_mem_NP` — the tautology decision problem `fun _ => true`
     belongs to `NP`.
  5. `PudlakFiniteDomain.IsCompleteFor.nonempty_of_NP` — every `NP`-complete decision problem
     admits at least one positive instance `∃ y, L y = true`.
  6. `PudlakFiniteDomain.isPolyTime_ite_id_const` — given `IsPolyTime L` and `y₀`, the
     conditional map `fun π => if L π then π else y₀` is polynomial-time computable
     (`3n + 4 + time(n)`).
  7. `PudlakFiniteDomain.sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP_strong` —
     strengthening of upstream `exists_of_P_eq_NP` eliminating the redundant hypothesis
     `(hne : ∃ y, L y = true)`.
  8. `PudlakFiniteDomain.sat_no_p_optimal_proof_system.variants.P_ne_NP_of_no_p_optimal` —
     direct contrapositive: if an `NP`-complete language has no p-optimal proof system, then
     `P ≠ NP`.
-/

open Computability Turing

section BitstringEncodings

class BitstringEncoding (α : Type*) extends Computability.Encoding α Bool

namespace BitstringEncoding

variable {α β : Type*}

def bitEncode [BitstringEncoding α] (a : α) : List Bool := toEncoding.encode a

def bitDecode [BitstringEncoding α] (l : List Bool) : Option α := toEncoding.decode l

@[simp]
theorem bitDecode_bitEncode [BitstringEncoding α] (a : α) : bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a

instance : BitstringEncoding Bool where
  encode b := [b]
  decode l := match l with
    | [b] => some b
    | _ => none
  decode_encode _ := rfl

def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none

@[simp]
theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, undelimit, ih]

@[simp]
theorem length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]; omega

def undelimitBlocksAux : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    (undelimit input).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·)

def undelimitBlocks (input : List Bool) : Option (List (List Bool)) :=
  undelimitBlocksAux input.length input

theorem length_le_length_flatten_delimit (l : List (List Bool)) :
    l.length ≤ ((l.map delimit).flatten).length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_delimit]
    omega

private theorem undelimitBlocksAux_flatten_delimit (l : List (List Bool)) (fuel : ℕ)
    (hfuel : l.length ≤ fuel) : undelimitBlocksAux fuel ((l.map delimit).flatten) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b t ih =>
    rw [List.length_cons] at hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hsub : t.length ≤ fuel' := by omega
      have hdel : ∃ c cs, delimit b = c :: cs := by
        cases b with
        | nil => exact ⟨false, [], rfl⟩
        | cons x xs => exact ⟨true, x :: delimit xs, rfl⟩
      rcases hdel with ⟨c, cs, hcc⟩
      simp only [List.map_cons, List.flatten_cons]
      rw [hcc, List.cons_append]
      simp only [undelimitBlocksAux]
      rw [← List.cons_append, ← hcc, undelimit_delimit]
      simp only [Option.bind_some, ih fuel' hsub, Option.map_some]

theorem undelimitBlocks_flatten_delimit (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l :=
  undelimitBlocksAux_flatten_delimit l _ (length_le_length_flatten_delimit l)

@[simp]
theorem mapM_bitDecode_map_bitEncode [BitstringEncoding α] (l : List α) :
    (l.map bitEncode).mapM bitDecode = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

instance [BitstringEncoding α] [BitstringEncoding β] : BitstringEncoding (α × β) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input :=
    match undelimit input with
    | none => none
    | some (block, rest) =>
      match bitDecode block, bitDecode rest with
      | some a, some b => some (a, b)
      | _, _ => none
  decode_encode p := by simp

instance [BitstringEncoding α] : BitstringEncoding (List α) where
  encode l := ((l.map bitEncode).map delimit).flatten
  decode input := (undelimitBlocks input).bind (·.mapM bitDecode)
  decode_encode l := by
    rw [undelimitBlocks_flatten_delimit (l.map bitEncode)]
    exact mapM_bitDecode_map_bitEncode l

end BitstringEncoding

end BitstringEncodings

namespace ComplexityTheory

abbrev DecisionProblem := List Bool → Bool

abbrev DecisionComplexityClass := Set DecisionProblem

def IsPolyTimeWithEncoding {α β Γα Γβ : Type} (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (f : α → β) :=
  Nonempty (TM2ComputableInPolyTime ea.encode eb.encode f)

def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α))
    (BitstringEncoding.toEncoding (α := β)) f

def P : DecisionComplexityClass :=
  { L | IsPolyTime L }

def NP : DecisionComplexityClass :=
  { L | ∃ (p : Polynomial ℕ), ∃ R : (List Bool × List Bool) → Bool,
      IsPolyTime R ∧
      ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) }

section ClosureLemmas

private lemma flip_bind_some {α : Type*} (f : α → Option α) (a : α) :
    flip bind f (some a) = f a := rfl

/-! ### Constant Boolean functions in polynomial time (`constTM`) -/

private def constTM (c : Bool) : FinTM2 where
  K := Unit
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Γk₀Fin := inferInstance
  Λ := Unit
  ΛFin := inferInstance
  main := ()
  σ := Option Bool
  σFin := inferInstance
  initialState := none
  m := fun _ =>
    .pop () (fun _ a => a) <|
    .branch (fun s => s.isSome)
      (.load (fun _ => none) <| .goto (fun _ => ()))
      (.load (fun _ => none) <| .push () (fun _ => c) .halt)

private abbrev constCfg (c : Bool) (l : Option Unit) (v : Option Bool) (s : Unit → List Bool) :
    (constTM c).Cfg :=
  ⟨l, v, s⟩

private lemma initList_constTM (c : Bool) (inp : List Bool) :
    initList (constTM c) inp = constCfg c (some ()) none (fun _ => inp) := by
  simp only [initList, constTM, constCfg]
  congr 1

private lemma haltList_constTM (c : Bool) (out : List Bool) :
    haltList (constTM c) out = constCfg c none none (fun _ => out) := by
  simp only [haltList, constTM, constCfg]
  congr 1

private lemma constTM_run (c : Bool) (rem : List Bool) :
    (flip bind (constTM c).step)^[rem.length + 1]
      (some (constCfg c (some ()) none (fun _ => rem))) =
      some (constCfg c none none (fun _ => [c])) := by
  induction rem with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    change (constTM c).step (constCfg c (some ()) none (fun _ => [])) =
      some (constCfg c none none (fun _ => [c]))
    simp only [FinTM2.step, TM2.step, constTM, constCfg, TM2.stepAux, List.head?_nil,
      List.tail_nil, Option.isSome_none, Bool.cond_false]
    congr 2
  | cons a as ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hstep :
        (constTM c).step (constCfg c (some ()) none (fun _ => a :: as)) =
          some (constCfg c (some ()) none (fun _ => as)) := by
      simp only [FinTM2.step, TM2.step, constTM, constCfg, TM2.stepAux, List.head?_cons,
        List.tail_cons, Option.isSome_some, Bool.cond_true]
      congr 2
    change (flip bind (constTM c).step)^[as.length + 1]
      ((constTM c).step (constCfg c (some ()) none (fun _ => a :: as))) = _
    rw [hstep]
    exact ih

/-- Every constant Boolean function on a bitstring-encoded type is polynomial-time computable. -/
theorem isPolyTime_const {α : Type} [BitstringEncoding α] (c : Bool) :
    IsPolyTime (fun _ : α => c) := by
  refine ⟨{
    tm := constTM c
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun x => by
      let inp : List Bool := (BitstringEncoding.toEncoding (α := α)).encode x
      refine ⟨⟨inp.length + 1, ?_⟩, ?_⟩
      · have hinit : initList (constTM c) (List.map (Equiv.refl Bool).invFun inp) =
            constCfg c (some ()) none (fun _ => inp) := by
          have hmap : List.map (Equiv.refl Bool).invFun inp = inp := List.map_id inp
          exact (congrArg (initList (constTM c)) hmap).trans (initList_constTM c inp)
        have hhalt : haltList (constTM c) (List.map (Equiv.refl Bool).invFun [c]) =
            constCfg c none none (fun _ => [c]) :=
          haltList_constTM c [c]
        exact (congrArg (fun cfg => (flip bind (constTM c).step)^[inp.length + 1] (some cfg))
          hinit).trans ((constTM_run c inp).trans (congrArg some hhalt.symm))
      · simp [inp, Polynomial.eval_add, Polynomial.eval_X]
  }⟩

/-! ### Boolean negation preserves polynomial time (`notTM`) -/

private abbrev NotΛ {α : Type} {ea : Encoding α Bool} {eaBool : Encoding Bool Bool}
    {f : α → Bool} (tmL : TM2ComputableInPolyTime ea.encode eaBool.encode f) : Type :=
  tmL.tm.Λ ⊕ Unit

private abbrev Notσ {α : Type} {ea : Encoding α Bool} {eaBool : Encoding Bool Bool}
    {f : α → Bool} (tmL : TM2ComputableInPolyTime ea.encode eaBool.encode f) : Type :=
  tmL.tm.σ × Bool

private def liftNotStmt {α : Type} {ea : Encoding α Bool} {eaBool : Encoding Bool Bool}
    {f : α → Bool} (tmL : TM2ComputableInPolyTime ea.encode eaBool.encode f) :
    TM2.Stmt tmL.tm.Γ tmL.tm.Λ tmL.tm.σ →
    TM2.Stmt tmL.tm.Γ (NotΛ tmL) (Notσ tmL)
  | .push k g q => .push k (fun s => g s.1) (liftNotStmt tmL q)
  | .peek k g q => .peek k (fun s a => (g s.1 a, s.2)) (liftNotStmt tmL q)
  | .pop k g q => .pop k (fun s a => (g s.1 a, s.2)) (liftNotStmt tmL q)
  | .load g q => .load (fun s => (g s.1, s.2)) (liftNotStmt tmL q)
  | .branch g q₁ q₂ => .branch (fun s => g s.1) (liftNotStmt tmL q₁) (liftNotStmt tmL q₂)
  | .goto g => .goto (fun s => .inl (g s.1))
  | .halt => .goto (fun _ => .inr ())

private def notProg {α : Type} {ea : Encoding α Bool} {eaBool : Encoding Bool Bool}
    {f : α → Bool} (tmL : TM2ComputableInPolyTime ea.encode eaBool.encode f) :
    NotΛ tmL → TM2.Stmt tmL.tm.Γ (NotΛ tmL) (Notσ tmL)
  | .inl l => liftNotStmt tmL (tmL.tm.m l)
  | .inr () =>
    .pop tmL.tm.k₁
      (fun s a => (s.1, match a with | some g => !(tmL.outputAlphabet g) | none => true)) <|
    .push tmL.tm.k₁ (fun s => tmL.outputAlphabet.invFun s.2) <|
    .load (fun s => (s.1, false)) .halt

private def notTM {α : Type} {ea : Encoding α Bool} {eaBool : Encoding Bool Bool}
    {f : α → Bool} (tmL : TM2ComputableInPolyTime ea.encode eaBool.encode f) : FinTM2 where
  K := tmL.tm.K
  kDecidableEq := tmL.tm.kDecidableEq
  kFin := tmL.tm.kFin
  k₀ := tmL.tm.k₀
  k₁ := tmL.tm.k₁
  Γ := tmL.tm.Γ
  Γk₀Fin := tmL.tm.Γk₀Fin
  Λ := NotΛ tmL
  ΛFin := by
    letI := tmL.tm.ΛFin
    infer_instance
  main := .inl tmL.tm.main
  σ := Notσ tmL
  σFin := by
    letI := tmL.tm.σFin
    infer_instance
  initialState := (tmL.tm.initialState, false)
  m := notProg tmL

private def embedNotCfg {α : Type} {ea : Encoding α Bool} {eaBool : Encoding Bool Bool}
    {f : α → Bool} (tmL : TM2ComputableInPolyTime ea.encode eaBool.encode f)
    (c : tmL.tm.Cfg) : (notTM tmL).Cfg :=
  ⟨match c.l with | some l' => some (.inl l') | none => some (.inr ()),
    (c.var, false), c.stk⟩

private lemma stepAux_liftNotStmt {α : Type} {ea : Encoding α Bool} {eaBool : Encoding Bool Bool}
    {f : α → Bool} (tmL : TM2ComputableInPolyTime ea.encode eaBool.encode f)
    (q : TM2.Stmt tmL.tm.Γ tmL.tm.Λ tmL.tm.σ)
    (v : tmL.tm.σ) (stk : ∀ k, List (tmL.tm.Γ k)) :
    letI := tmL.tm.kDecidableEq
    let c := TM2.stepAux q v stk
    TM2.stepAux (liftNotStmt tmL q) (v, false) stk =
      ⟨match c.l with | some l' => some (.inl l') | none => some (.inr ()),
        (c.var, false), c.stk⟩ := by
  let _ := tmL.tm.kDecidableEq
  induction q generalizing v stk with
  | push k g q ih =>
    simp only [liftNotStmt, TM2.stepAux]
    exact ih v (Function.update stk k (g v :: stk k))
  | peek k g q ih =>
    simp only [liftNotStmt, TM2.stepAux]
    exact ih (g v (stk k).head?) stk
  | pop k g q ih =>
    simp only [liftNotStmt, TM2.stepAux]
    exact ih (g v (stk k).head?) (Function.update stk k (stk k).tail)
  | load g q ih =>
    simp only [liftNotStmt, TM2.stepAux]
    exact ih (g v) stk
  | branch g q₁ q₂ ih₁ ih₂ =>
    simp only [liftNotStmt, TM2.stepAux]
    cases g v
    · exact ih₂ v stk
    · exact ih₁ v stk
  | goto g =>
    simp [liftNotStmt, TM2.stepAux]
  | halt =>
    simp [liftNotStmt, TM2.stepAux]

private lemma step_embedNotCfg {α : Type} {ea : Encoding α Bool} {eaBool : Encoding Bool Bool}
    {f : α → Bool} (tmL : TM2ComputableInPolyTime ea.encode eaBool.encode f)
    (c c' : tmL.tm.Cfg) (hstep : tmL.tm.step c = some c') :
    (notTM tmL).step (embedNotCfg tmL c) = some (embedNotCfg tmL c') := by
  rcases c with ⟨l, v, stk⟩
  cases l with
  | none => simp [FinTM2.step, TM2.step] at hstep
  | some l₀ =>
    simp only [FinTM2.step, TM2.step] at hstep
    cases hstep
    let _ := tmL.tm.kDecidableEq
    change some (TM2.stepAux (liftNotStmt tmL (tmL.tm.m l₀)) (v, false) stk) =
      some (embedNotCfg tmL (TM2.stepAux (tmL.tm.m l₀) v stk))
    exact congrArg some (stepAux_liftNotStmt tmL (tmL.tm.m l₀) v stk)

private lemma sim_notTM_eq {α : Type} {ea : Encoding α Bool} {eaBool : Encoding Bool Bool}
    {f : α → Bool} (tmL : TM2ComputableInPolyTime ea.encode eaBool.encode f)
    (n : ℕ) (c c' : tmL.tm.Cfg)
    (heval : (flip bind tmL.tm.step)^[n] (some c) = some c') :
    (flip bind (notTM tmL).step)^[n] (some (embedNotCfg tmL c)) =
      some (embedNotCfg tmL c') := by
  induction n generalizing c with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at heval ⊢
    cases hst : tmL.tm.step c with
    | none =>
      rw [flip_bind_some, hst] at heval
      have : (flip bind tmL.tm.step)^[n] none = none := by
        clear heval ih hst
        induction n with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [this] at heval
      cases heval
    | some c₁ =>
      rw [flip_bind_some, hst] at heval
      rw [flip_bind_some, step_embedNotCfg tmL c c₁ hst]
      exact ih c₁ heval

private lemma notTM_flip_step {α : Type} {ea : Encoding α Bool} {eaBool : Encoding Bool Bool}
    {f : α → Bool} (tmL : TM2ComputableInPolyTime ea.encode eaBool.encode f) (b : Bool) :
    (flip bind (notTM tmL).step)^[1]
      (some (embedNotCfg tmL (haltList tmL.tm [tmL.outputAlphabet.invFun b]))) =
      some (haltList (notTM tmL) [tmL.outputAlphabet.invFun (!b)]) := by
  let _ := tmL.tm.kDecidableEq
  have hl : (haltList tmL.tm [tmL.outputAlphabet.invFun b]).l = none := rfl
  have hv : (haltList tmL.tm [tmL.outputAlphabet.invFun b]).var = tmL.tm.initialState := rfl
  rw [Function.iterate_one, flip_bind_some, embedNotCfg, hl, hv]
  simp only [FinTM2.step, TM2.step, notTM, notProg, TM2.stepAux, haltList]
  congr 2
  funext k
  by_cases h : k = tmL.tm.k₁
  · subst h
    simp [Function.update]
    rfl
  · simp [Function.update, h]

/-- Boolean negation preserves polynomial-time computability. -/
theorem isPolyTime_not {α : Type} [BitstringEncoding α] {f : α → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => !f x) := by
  rcases hf with ⟨tmL⟩
  let ea : Encoding α Bool := BitstringEncoding.toEncoding
  refine ⟨{
    tm := notTM tmL
    inputAlphabet := tmL.inputAlphabet
    outputAlphabet := tmL.outputAlphabet
    time := tmL.time + Polynomial.C 1
    outputsFun := fun x => by
      let inp := List.map tmL.inputAlphabet.invFun (ea.encode x)
      let hLrun := tmL.outputsFun x
      have hinit : initList (notTM tmL) inp = embedNotCfg tmL (initList tmL.tm inp) := rfl
      let h1 : StateTransition.EvalsTo (notTM tmL).step
          (embedNotCfg tmL (initList tmL.tm inp))
          (some (embedNotCfg tmL (haltList tmL.tm [tmL.outputAlphabet.invFun (f x)]))) :=
        ⟨hLrun.steps, sim_notTM_eq tmL hLrun.steps (initList tmL.tm inp)
          (haltList tmL.tm [tmL.outputAlphabet.invFun (f x)]) hLrun.evals_in_steps⟩
      let h2 : StateTransition.EvalsTo (notTM tmL).step
          (embedNotCfg tmL (haltList tmL.tm [tmL.outputAlphabet.invFun (f x)]))
          (some (haltList (notTM tmL) [tmL.outputAlphabet.invFun (!(f x))])) :=
        ⟨1, notTM_flip_step tmL (f x)⟩
      let htot := StateTransition.EvalsTo.trans (notTM tmL).step _ _ _ h1 h2
      refine ⟨⟨htot.steps, ?_⟩, ?_⟩
      · exact (congrArg (fun c => (flip bind (notTM tmL).step)^[htot.steps] (some c))
          hinit).trans htot.evals_in_steps
      · have hsteps : htot.steps = hLrun.steps + 1 := by
          change 1 + hLrun.steps = hLrun.steps + 1
          omega
        have hbound : hLrun.steps ≤ tmL.time.eval (ea.encode x).length := hLrun.steps_le_m
        have heval : (tmL.time + Polynomial.C 1).eval (ea.encode x).length =
            tmL.time.eval (ea.encode x).length + 1 := by
          simp [Polynomial.eval_add]
        dsimp only [ea] at hbound heval ⊢
        rw [hsteps, heval]
        omega
  }⟩

/-- Complexity class `P` is closed under complement. -/
theorem P_closed_compl {L : DecisionProblem} (hL : L ∈ P) : (fun x => !L x) ∈ P :=
  isPolyTime_not hL

end ClosureLemmas

end ComplexityTheory

namespace PudlakFiniteDomain

open ComplexityTheory BitstringEncoding

def ManyOneReducible (A B : DecisionProblem) : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, A x = B (f x)

def IsCompleteFor (C : DecisionComplexityClass) (L : DecisionProblem) : Prop :=
  L ∈ C ∧ ∀ L' ∈ C, ManyOneReducible L' L

def IsProofSystem (L : DecisionProblem) (P : List Bool → List Bool) : Prop :=
  IsPolyTime P ∧ ∀ y, L y ↔ ∃ π, P π = y

def PSimulates (P Q : List Bool → List Bool) : Prop :=
  ∃ h : List Bool → List Bool, IsPolyTime h ∧ ∀ π, P (h π) = Q π

def IsPOptimalProofSystem (L : DecisionProblem) (P : List Bool → List Bool) : Prop :=
  IsProofSystem L P ∧ ∀ Q, IsProofSystem L Q → PSimulates P Q

/-- The constant-`true` language belongs to `NP`. -/
theorem const_true_mem_NP : (fun _ : List Bool => true) ∈ NP :=
  ⟨0, fun _ => true, isPolyTime_const true, fun _ => ⟨fun _ => ⟨[], by simp⟩, fun _ => rfl⟩⟩

/-- Every `NP`-complete decision problem admits at least one positive instance `∃ y, L y = true`.
This shows that the `(hne : ∃ y, L y = true)` hypothesis in upstream
`sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP` is mathematically redundant. -/
theorem IsCompleteFor.nonempty_of_NP {L : DecisionProblem} (hL : IsCompleteFor NP L) :
    ∃ y, L y = true := by
  rcases hL.2 (fun _ => true) const_true_mem_NP with ⟨f, _, hf⟩
  exact ⟨f [], (hf []).symm⟩

section Wrapper

variable {L : DecisionProblem}

private abbrev eaList : Encoding (List Bool) Bool := BitstringEncoding.toEncoding
private abbrev eaBool : Encoding Bool Bool := BitstringEncoding.toEncoding

local instance instDecEqTmK (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L) :
    DecidableEq tmL.tm.K := tmL.tm.kDecidableEq

private lemma flip_bind_some {α : Type*} (f : α → Option α) (a : α) :
    flip bind f (some a) = f a := rfl

private abbrev WrapK (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L) : Type :=
  tmL.tm.K ⊕ Fin 3

private abbrev wrapΓ (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L) :
    WrapK tmL → Type
  | .inl k => tmL.tm.Γ k
  | .inr _ => tmL.tm.Γ tmL.tm.k₀

private abbrev WrapΛ (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L) : Type :=
  tmL.tm.Λ ⊕ Fin 5

private abbrev Wrapσ (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L) : Type :=
  tmL.tm.σ × Option (tmL.tm.Γ tmL.tm.k₀) × Bool

private def pushList {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | a :: as, q => .push k (fun _ => a) (pushList k as q)

private def liftStmt (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L) :
    TM2.Stmt tmL.tm.Γ tmL.tm.Λ tmL.tm.σ →
    TM2.Stmt (wrapΓ tmL) (WrapΛ tmL) (Wrapσ tmL)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftStmt tmL q)
  | .peek k f q => .peek (.inl k) (fun s a => (f s.1 a, s.2.1, s.2.2)) (liftStmt tmL q)
  | .pop k f q => .pop (.inl k) (fun s a => (f s.1 a, s.2.1, s.2.2)) (liftStmt tmL q)
  | .load f q => .load (fun s => (f s.1, s.2.1, s.2.2)) (liftStmt tmL q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt tmL q₁) (liftStmt tmL q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr 2)

private def wrapProg (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (y₀ : List Bool) : WrapΛ tmL → TM2.Stmt (wrapΓ tmL) (WrapΛ tmL) (Wrapσ tmL)
  | .inl l => liftStmt tmL (tmL.tm.m l)
  | .inr ⟨0, _⟩ =>
    .pop (.inl tmL.tm.k₀) (fun s a => (s.1, a, s.2.2)) <|
    .branch (fun s => s.2.1.isSome)
      (.push (.inr 0) (fun s => s.2.1.getD (tmL.inputAlphabet.invFun false)) <|
       .push (.inr 1) (fun s => s.2.1.getD (tmL.inputAlphabet.invFun false)) <|
       .load (fun s => (s.1, none, s.2.2)) <|
       .goto (fun _ => .inr 0))
      (.load (fun s => (s.1, none, s.2.2)) <|
       .goto (fun _ => .inr 1))
  | .inr ⟨1, _⟩ =>
    .pop (.inr 0) (fun s a => (s.1, a, s.2.2)) <|
    .branch (fun s => s.2.1.isSome)
      (.push (.inl tmL.tm.k₀) (fun s => s.2.1.getD (tmL.inputAlphabet.invFun false)) <|
       .load (fun s => (s.1, none, s.2.2)) <|
       .goto (fun _ => .inr 1))
      (.load (fun s => (s.1, none, s.2.2)) <|
       .goto (fun _ => .inl tmL.tm.main))
  | .inr ⟨2, _⟩ =>
    .pop (.inl tmL.tm.k₁)
      (fun s a => (s.1, none, match a with | some g => tmL.outputAlphabet g | none => false)) <|
    .branch (fun s => s.2.2)
      (.load (fun s => (s.1, none, false)) <| .goto (fun _ => .inr 3))
      (.load (fun s => (s.1, none, false)) <| .goto (fun _ => .inr 4))
  | .inr ⟨3, _⟩ =>
    .pop (.inr 1) (fun s a => (s.1, a, s.2.2)) <|
    .branch (fun s => s.2.1.isSome)
      (.push (.inr 2) (fun s => s.2.1.getD (tmL.inputAlphabet.invFun false)) <|
       .load (fun s => (s.1, none, s.2.2)) <|
       .goto (fun _ => .inr 3))
      (.load (fun s => (s.1, none, s.2.2)) <|
       .halt)
  | .inr ⟨4, _⟩ =>
    .pop (.inr 1) (fun s a => (s.1, a, s.2.2)) <|
    .branch (fun s => s.2.1.isSome)
      (.load (fun s => (s.1, none, s.2.2)) <|
       .goto (fun _ => .inr 4))
      (.load (fun s => (s.1, none, s.2.2)) <|
       pushList (.inr 2) (List.map tmL.inputAlphabet.invFun (eaList.encode y₀)).reverse .halt)

private def wrapTM (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (y₀ : List Bool) : FinTM2 where
  K := WrapK tmL
  kDecidableEq := inferInstance
  kFin := by
    letI := tmL.tm.kFin
    infer_instance
  k₀ := .inl tmL.tm.k₀
  k₁ := .inr 2
  Γ := wrapΓ tmL
  Γk₀Fin := tmL.tm.Γk₀Fin
  Λ := WrapΛ tmL
  ΛFin := by
    letI := tmL.tm.ΛFin
    infer_instance
  main := .inr 0
  σ := Wrapσ tmL
  σFin := by
    letI := tmL.tm.σFin
    letI := tmL.tm.Γk₀Fin
    infer_instance
  initialState := (tmL.tm.initialState, none, false)
  m := wrapProg tmL y₀

private abbrev wrapCfg (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (y₀ : List Bool) (l : Option (WrapΛ tmL)) (v : Wrapσ tmL)
    (s : ∀ k, List (wrapΓ tmL k)) : (wrapTM tmL y₀).Cfg :=
  ⟨l, v, s⟩

private def mkStk (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (base : ∀ k, List (tmL.tm.Γ k))
    (s0 s1 s2 : List (tmL.tm.Γ tmL.tm.k₀)) : ∀ k, List (wrapΓ tmL k)
  | .inl k => base k
  | .inr ⟨0, _⟩ => s0
  | .inr ⟨1, _⟩ => s1
  | .inr ⟨2, _⟩ => s2

private lemma mkStk_update_inl (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    {inst : DecidableEq (WrapK tmL)}
    (base : ∀ k, List (tmL.tm.Γ k)) (s0 s1 s2 : List (tmL.tm.Γ tmL.tm.k₀))
    (k : tmL.tm.K) (v : List (tmL.tm.Γ k)) :
    @Function.update _ _ inst (mkStk tmL base s0 s1 s2) (.inl k) v =
      mkStk tmL (Function.update base k v) s0 s1 s2 := by
  funext x
  cases x with
  | inl k' =>
    by_cases h : k' = k
    · subst h; simp [mkStk]
    · simp [mkStk, Function.update_of_ne, h]
  | inr i =>
    rw [Function.update_of_ne (by simp)]
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

private lemma mkStk_inl (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (base : ∀ k, List (tmL.tm.Γ k)) (s0 s1 s2 : List (tmL.tm.Γ tmL.tm.k₀)) (k : tmL.tm.K) :
    mkStk tmL base s0 s1 s2 (.inl k) = base k := rfl

private lemma mkStk_0 (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (base : ∀ k, List (tmL.tm.Γ k)) (s0 s1 s2 : List (tmL.tm.Γ tmL.tm.k₀)) :
    mkStk tmL base s0 s1 s2 (.inr 0) = s0 := rfl

private lemma mkStk_1 (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (base : ∀ k, List (tmL.tm.Γ k)) (s0 s1 s2 : List (tmL.tm.Γ tmL.tm.k₀)) :
    mkStk tmL base s0 s1 s2 (.inr 1) = s1 := rfl

private def emptyBase (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L) :
    ∀ k, List (tmL.tm.Γ k) := fun _ => []

private def oneBase (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (s : List (tmL.tm.Γ tmL.tm.k₀)) : ∀ k, List (tmL.tm.Γ k) :=
  Function.update (emptyBase tmL) tmL.tm.k₀ s

private lemma oneBase_k₀ (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (s : List (tmL.tm.Γ tmL.tm.k₀)) :
    oneBase tmL s tmL.tm.k₀ = s := by simp [oneBase]

private lemma initList_wrapTM_eq (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (y₀ : List Bool) (inp : List (tmL.tm.Γ tmL.tm.k₀)) :
    initList (wrapTM tmL y₀) inp =
      wrapCfg tmL y₀ (some (.inr 0)) (tmL.tm.initialState, none, false)
        (mkStk tmL (oneBase tmL inp) [] [] []) := by
  simp only [initList, wrapTM, wrapCfg]
  congr 1
  funext x
  cases x with
  | inl k =>
    by_cases h : k = tmL.tm.k₀
    · subst h; simp [mkStk, oneBase]; rfl
    · simp [mkStk, oneBase, emptyBase, h]
  | inr i =>
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [mkStk]

private lemma haltList_wrapTM_eq (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (y₀ : List Bool) (out : List (tmL.tm.Γ tmL.tm.k₀)) :
    haltList (wrapTM tmL y₀) out =
      wrapCfg tmL y₀ none (tmL.tm.initialState, none, false)
        (mkStk tmL (emptyBase tmL) [] [] out) := by
  simp only [haltList, wrapTM, wrapCfg]
  congr 1
  funext x
  cases x with
  | inl k => simp [mkStk, emptyBase]
  | inr i =>
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ => simp [mkStk]
    | ⟨2, _⟩ => simp [mkStk]; rfl

private lemma oneBase_eq_initList_stk (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (inp : List (tmL.tm.Γ tmL.tm.k₀)) :
    oneBase tmL inp = (initList tmL.tm inp).stk := by
  funext k
  by_cases h : k = tmL.tm.k₀
  · subst h; simp [oneBase, initList]
  · simp [oneBase, emptyBase, initList, h]

private lemma stepAux_pushList {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (as : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (pushList k as q) v S =
      TM2.stepAux q v (Function.update S k (as.reverse ++ S k)) := by
  induction as generalizing S with
  | nil => simp [pushList]
  | cons a as ih =>
    simp only [pushList, TM2.stepAux, ih, Function.update_self, Function.update_idem,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma stepAux_liftStmt (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (q : TM2.Stmt tmL.tm.Γ tmL.tm.Λ tmL.tm.σ)
    (v : tmL.tm.σ) (base : ∀ k, List (tmL.tm.Γ k))
    (s0 s1 s2 : List (tmL.tm.Γ tmL.tm.k₀)) :
    let c := TM2.stepAux q v base
    TM2.stepAux (liftStmt tmL q) (v, none, false) (mkStk tmL base s0 s1 s2) =
      ⟨match c.l with | some l' => some (.inl l') | none => some (.inr 2),
        (c.var, none, false),
        mkStk tmL c.stk s0 s1 s2⟩ := by
  induction q generalizing v base with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk_inl, mkStk_update_inl]
    exact ih v (Function.update base k (f v :: base k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk_inl]
    exact ih (f v (base k).head?) base
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk_inl, mkStk_update_inl]
    exact ih (f v (base k).head?) (Function.update base k (base k).tail)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v) base
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v base
    · exact ih₁ v base
  | goto f =>
    simp [liftStmt, TM2.stepAux]
  | halt =>
    simp [liftStmt, TM2.stepAux]

private def embedCfg (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (y₀ : List Bool) (s1 : List (tmL.tm.Γ tmL.tm.k₀)) (c : tmL.tm.Cfg) :
    (wrapTM tmL y₀).Cfg :=
  wrapCfg tmL y₀ (match c.l with | some l' => some (.inl l') | none => some (.inr 2))
    (c.var, none, false)
    (mkStk tmL c.stk [] s1 [])

private lemma step_embedCfg (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (y₀ : List Bool) (s1 : List (tmL.tm.Γ tmL.tm.k₀))
    (c c' : tmL.tm.Cfg) (hstep : tmL.tm.step c = some c') :
    (wrapTM tmL y₀).step (embedCfg tmL y₀ s1 c) = some (embedCfg tmL y₀ s1 c') := by
  rcases c with ⟨l, v, base⟩
  cases l with
  | none => simp [FinTM2.step, TM2.step] at hstep
  | some l₀ =>
    simp only [FinTM2.step, TM2.step] at hstep
    cases hstep
    change some (TM2.stepAux (liftStmt tmL (tmL.tm.m l₀)) (v, none, false) (mkStk tmL base [] s1 [])) =
      some (embedCfg tmL y₀ s1 (TM2.stepAux (tmL.tm.m l₀) v base))
    exact congrArg some (stepAux_liftStmt tmL (tmL.tm.m l₀) v base [] s1 [])

private lemma sim_tmL_eq (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (y₀ : List Bool) (s1 : List (tmL.tm.Γ tmL.tm.k₀))
    (n : ℕ) (c c' : tmL.tm.Cfg)
    (heval : (flip bind tmL.tm.step)^[n] (some c) = some c') :
    (flip bind (wrapTM tmL y₀).step)^[n] (some (embedCfg tmL y₀ s1 c)) =
      some (embedCfg tmL y₀ s1 c') := by
  induction n generalizing c with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at heval ⊢
    cases hst : tmL.tm.step c with
    | none =>
      rw [flip_bind_some, hst] at heval
      have : (flip bind tmL.tm.step)^[n] none = none := by
        clear heval ih hst
        induction n with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [this] at heval
      cases heval
    | some c₁ =>
      rw [flip_bind_some, hst] at heval
      rw [flip_bind_some, step_embedCfg tmL y₀ s1 c c₁ hst]
      exact ih c₁ heval

private lemma phase1_eq (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (y₀ : List Bool) (rem s0 s1 : List (tmL.tm.Γ tmL.tm.k₀)) :
    (flip bind (wrapTM tmL y₀).step)^[rem.length + 1]
      (some (wrapCfg tmL y₀ (some (.inr 0)) (tmL.tm.initialState, none, false)
        (mkStk tmL (oneBase tmL rem) s0 s1 []))) =
      some (wrapCfg tmL y₀ (some (.inr 1)) (tmL.tm.initialState, none, false)
        (mkStk tmL (emptyBase tmL) (rem.reverse ++ s0) (rem.reverse ++ s1) [])) := by
  induction rem generalizing s0 s1 with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some]
    simp only [FinTM2.step, TM2.step, wrapTM, wrapProg, wrapCfg, TM2.stepAux, mkStk_inl,
      oneBase_k₀, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      List.reverse_nil, List.nil_append]
    congr 2
    funext x
    cases x with
    | inl k =>
      by_cases h : k = tmL.tm.k₀
      · subst h; simp [Function.update, mkStk, emptyBase]
      · simp [Function.update, mkStk, oneBase, emptyBase, h]
    | inr i =>
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [Function.update, mkStk]
  | cons a as ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hstep :
        (wrapTM tmL y₀).step
          (wrapCfg tmL y₀ (some (.inr 0)) (tmL.tm.initialState, none, false)
            (mkStk tmL (oneBase tmL (a :: as)) s0 s1 [])) =
        some (wrapCfg tmL y₀ (some (.inr 0)) (tmL.tm.initialState, none, false)
          (mkStk tmL (oneBase tmL as) (a :: s0) (a :: s1) [])) := by
      simp only [FinTM2.step, TM2.step, wrapTM, wrapProg, wrapCfg, TM2.stepAux, mkStk_inl,
        oneBase_k₀, List.head?_cons, List.tail_cons, Option.isSome_some,
        Option.getD_some, Bool.cond_true]
      congr 2
      funext x
      cases x with
      | inl k =>
        by_cases h : k = tmL.tm.k₀
        · subst h; simp [Function.update, mkStk, oneBase]
        · simp [Function.update, mkStk, oneBase, emptyBase, h]
      | inr i =>
        match i with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [Function.update, mkStk, Fin.ext_iff]
    rw [flip_bind_some, hstep, ih (a :: s0) (a :: s1)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma phase2_eq (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (y₀ : List Bool) (s0 acc s1 : List (tmL.tm.Γ tmL.tm.k₀)) :
    (flip bind (wrapTM tmL y₀).step)^[s0.length + 1]
      (some (wrapCfg tmL y₀ (some (.inr 1)) (tmL.tm.initialState, none, false)
        (mkStk tmL (oneBase tmL acc) s0 s1 []))) =
      some (wrapCfg tmL y₀ (some (.inl tmL.tm.main)) (tmL.tm.initialState, none, false)
        (mkStk tmL (oneBase tmL (s0.reverse ++ acc)) [] s1 [])) := by
  induction s0 generalizing acc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some]
    simp only [FinTM2.step, TM2.step, wrapTM, wrapProg, wrapCfg, TM2.stepAux, mkStk_0,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      List.reverse_nil, List.nil_append]
    congr 2
    funext x
    cases x with
    | inl k => simp [Function.update, mkStk]
    | inr i =>
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [Function.update, mkStk, Fin.ext_iff]
  | cons a as ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hstep :
        (wrapTM tmL y₀).step
          (wrapCfg tmL y₀ (some (.inr 1)) (tmL.tm.initialState, none, false)
            (mkStk tmL (oneBase tmL acc) (a :: as) s1 [])) =
        some (wrapCfg tmL y₀ (some (.inr 1)) (tmL.tm.initialState, none, false)
          (mkStk tmL (oneBase tmL (a :: acc)) as s1 [])) := by
      simp only [FinTM2.step, TM2.step, wrapTM, wrapProg, wrapCfg, TM2.stepAux, mkStk_0,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true]
      congr 2
      funext x
      cases x with
      | inl k =>
        by_cases h : k = tmL.tm.k₀
        · subst h; simp [Function.update, mkStk, oneBase]
        · simp [Function.update, mkStk, oneBase, emptyBase, h]
      | inr i =>
        match i with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [Function.update, mkStk, Fin.ext_iff]
    rw [flip_bind_some, hstep, ih (a :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma phase4_eq (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (y₀ : List Bool) (b : Bool) (s1 : List (tmL.tm.Γ tmL.tm.k₀)) :
    (flip bind (wrapTM tmL y₀).step)^[1]
      (some (embedCfg tmL y₀ s1 (haltList tmL.tm [tmL.outputAlphabet.invFun b]))) =
      some (wrapCfg tmL y₀ (some (if b then .inr 3 else .inr 4)) (tmL.tm.initialState, none, false)
        (mkStk tmL (emptyBase tmL) [] s1 [])) := by
  have hl : (haltList tmL.tm [tmL.outputAlphabet.invFun b]).l = none := rfl
  have hv : (haltList tmL.tm [tmL.outputAlphabet.invFun b]).var = tmL.tm.initialState := rfl
  have hhead : (haltList tmL.tm [tmL.outputAlphabet.invFun b]).stk tmL.tm.k₁ =
      [tmL.outputAlphabet.invFun b] := by
    simp [haltList]
  have hrb : tmL.outputAlphabet (tmL.outputAlphabet.invFun b) = b :=
    tmL.outputAlphabet.right_inv b
  rw [Function.iterate_one, flip_bind_some, embedCfg, hl, hv]
  simp only [wrapCfg, FinTM2.step, TM2.step, wrapTM, wrapProg, TM2.stepAux, mkStk_inl,
    hhead, List.head?_cons, hrb]
  cases b <;> (
    simp only [Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ↓reduceIte]
    congr 2
    funext x
    cases x with
    | inl k =>
      by_cases h : k = tmL.tm.k₁
      · subst h; simp [Function.update, mkStk, emptyBase]
      · simp [Function.update, mkStk, haltList, emptyBase, h]
    | inr i =>
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [Function.update, mkStk]
  )

private lemma phase5_eq (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (y₀ : List Bool) (s1 acc : List (tmL.tm.Γ tmL.tm.k₀)) :
    (flip bind (wrapTM tmL y₀).step)^[s1.length + 1]
      (some (wrapCfg tmL y₀ (some (.inr 3)) (tmL.tm.initialState, none, false)
        (mkStk tmL (emptyBase tmL) [] s1 acc))) =
      some (wrapCfg tmL y₀ none (tmL.tm.initialState, none, false)
        (mkStk tmL (emptyBase tmL) [] [] (s1.reverse ++ acc))) := by
  induction s1 generalizing acc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some]
    simp only [FinTM2.step, TM2.step, wrapTM, wrapProg, wrapCfg, TM2.stepAux, mkStk_1,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      List.reverse_nil, List.nil_append]
    congr 2
    funext x
    cases x with
    | inl k => simp [Function.update, mkStk]
    | inr i =>
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [Function.update, mkStk, Fin.ext_iff]
  | cons a as ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hstep :
        (wrapTM tmL y₀).step
          (wrapCfg tmL y₀ (some (.inr 3)) (tmL.tm.initialState, none, false)
            (mkStk tmL (emptyBase tmL) [] (a :: as) acc)) =
        some (wrapCfg tmL y₀ (some (.inr 3)) (tmL.tm.initialState, none, false)
          (mkStk tmL (emptyBase tmL) [] as (a :: acc))) := by
      simp only [FinTM2.step, TM2.step, wrapTM, wrapProg, wrapCfg, TM2.stepAux, mkStk_1,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true]
      congr 2
      funext x
      cases x with
      | inl k => simp [Function.update, mkStk]
      | inr i =>
        match i with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [Function.update, mkStk, Fin.ext_iff]
    rw [flip_bind_some, hstep, ih (a :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma phase6_eq (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (y₀ : List Bool) (s1 : List (tmL.tm.Γ tmL.tm.k₀)) :
    (flip bind (wrapTM tmL y₀).step)^[s1.length + 1]
      (some (wrapCfg tmL y₀ (some (.inr 4)) (tmL.tm.initialState, none, false)
        (mkStk tmL (emptyBase tmL) [] s1 []))) =
      some (wrapCfg tmL y₀ none (tmL.tm.initialState, none, false)
        (mkStk tmL (emptyBase tmL) [] []
          (List.map tmL.inputAlphabet.invFun (eaList.encode y₀)))) := by
  induction s1 with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some]
    simp only [FinTM2.step, TM2.step, wrapTM, wrapProg, wrapCfg, TM2.stepAux, mkStk_1,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
    congr 1
    refine (stepAux_pushList (.inr 2)
      (List.map tmL.inputAlphabet.invFun (eaList.encode y₀)).reverse .halt
      (tmL.tm.initialState, none, false)
      (Function.update (mkStk tmL (emptyBase tmL) [] [] []) (.inr 1) [])).trans ?_
    simp only [TM2.stepAux, List.reverse_reverse]
    congr 1
    funext x
    cases x with
    | inl k => simp [Function.update, mkStk]
    | inr i =>
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [Function.update, mkStk, Fin.ext_iff]
  | cons a as ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hstep :
        (wrapTM tmL y₀).step
          (wrapCfg tmL y₀ (some (.inr 4)) (tmL.tm.initialState, none, false)
            (mkStk tmL (emptyBase tmL) [] (a :: as) [])) =
        some (wrapCfg tmL y₀ (some (.inr 4)) (tmL.tm.initialState, none, false)
          (mkStk tmL (emptyBase tmL) [] as [])) := by
      simp only [FinTM2.step, TM2.step, wrapTM, wrapProg, wrapCfg, TM2.stepAux, mkStk_1,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true]
      congr 2
      funext x
      cases x with
      | inl k => simp [Function.update, mkStk]
      | inr i =>
        match i with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [Function.update, mkStk, Fin.ext_iff]
    rw [flip_bind_some, hstep]
    exact ih

private noncomputable def wrapPolyTime (tmL : TM2ComputableInPolyTime eaList.encode eaBool.encode L)
    (y₀ : List Bool) :
    TM2ComputableInPolyTime eaList.encode eaList.encode
      (fun π : List Bool => if L π then π else y₀) where
  tm := wrapTM tmL y₀
  inputAlphabet := tmL.inputAlphabet
  outputAlphabet := tmL.inputAlphabet
  time := Polynomial.C 3 * Polynomial.X + Polynomial.C 4 + tmL.time
  outputsFun := fun π => by
    let inp : List (tmL.tm.Γ tmL.tm.k₀) := List.map tmL.inputAlphabet.invFun (eaList.encode π)
    have hinp_len : inp.length = (eaList.encode π).length := List.length_map _
    let hLrun := tmL.outputsFun π
    let c0 : (wrapTM tmL y₀).Cfg :=
      wrapCfg tmL y₀ (some (.inr 0)) (tmL.tm.initialState, none, false)
        (mkStk tmL (oneBase tmL inp) [] [] [])
    let c1 : (wrapTM tmL y₀).Cfg :=
      wrapCfg tmL y₀ (some (.inr 1)) (tmL.tm.initialState, none, false)
        (mkStk tmL (emptyBase tmL) inp.reverse inp.reverse [])
    let c2 : (wrapTM tmL y₀).Cfg :=
      wrapCfg tmL y₀ (some (.inl tmL.tm.main)) (tmL.tm.initialState, none, false)
        (mkStk tmL (oneBase tmL inp) [] inp.reverse [])
    let c3 : (wrapTM tmL y₀).Cfg :=
      embedCfg tmL y₀ inp.reverse (haltList tmL.tm [tmL.outputAlphabet.invFun (L π)])
    let c4 : (wrapTM tmL y₀).Cfg :=
      wrapCfg tmL y₀ (some (if L π then .inr 3 else .inr 4)) (tmL.tm.initialState, none, false)
        (mkStk tmL (emptyBase tmL) [] inp.reverse [])
    have h1eq : (flip bind (wrapTM tmL y₀).step)^[inp.length + 1] (some c0) = some c1 := by
      simpa [c0, c1] using phase1_eq tmL y₀ inp [] []
    let h1 : StateTransition.EvalsTo (wrapTM tmL y₀).step c0 (some c1) :=
      ⟨inp.length + 1, h1eq⟩
    have h2eq : (flip bind (wrapTM tmL y₀).step)^[inp.length + 1] (some c1) = some c2 := by
      have hempty : oneBase tmL [] = emptyBase tmL := by
        funext k
        by_cases h : k = tmL.tm.k₀
        · subst h; simp [oneBase, emptyBase]
        · simp [oneBase, emptyBase, h]
      have h := phase2_eq tmL y₀ inp.reverse [] inp.reverse
      rw [List.length_reverse, List.reverse_reverse, List.append_nil, hempty] at h
      exact h
    let h2 : StateTransition.EvalsTo (wrapTM tmL y₀).step c1 (some c2) :=
      ⟨inp.length + 1, h2eq⟩
    have hc2_eq : c2 = embedCfg tmL y₀ inp.reverse (initList tmL.tm inp) := by
      simp only [c2, embedCfg, wrapCfg, initList]
      congr 1
      exact congrArg (fun b => mkStk tmL b [] inp.reverse []) (oneBase_eq_initList_stk tmL inp)
    have h3eq : (flip bind (wrapTM tmL y₀).step)^[hLrun.steps] (some c2) = some c3 := by
      rw [hc2_eq]
      exact sim_tmL_eq tmL y₀ inp.reverse hLrun.steps (initList tmL.tm inp)
        (haltList tmL.tm [tmL.outputAlphabet.invFun (L π)]) hLrun.evals_in_steps
    let h3 : StateTransition.EvalsTo (wrapTM tmL y₀).step c2 (some c3) :=
      ⟨hLrun.steps, h3eq⟩
    let h4 : StateTransition.EvalsTo (wrapTM tmL y₀).step c3 (some c4) :=
      ⟨1, phase4_eq tmL y₀ (L π) inp.reverse⟩
    let c5 : (wrapTM tmL y₀).Cfg :=
      haltList (wrapTM tmL y₀)
        (List.map tmL.inputAlphabet.invFun (eaList.encode (if L π then π else y₀)))
    have h5eq : (flip bind (wrapTM tmL y₀).step)^[inp.length + 1] (some c4) = some c5 := by
      cases hLπ : L π with
      | true =>
        have h := phase5_eq tmL y₀ inp.reverse []
        rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h
        have h' := h.trans (congrArg some (haltList_wrapTM_eq tmL y₀ inp).symm)
        dsimp only [c4, c5]
        rw [hLπ]
        exact h'
      | false =>
        have h := phase6_eq tmL y₀ inp.reverse
        rw [List.length_reverse] at h
        have h' := h.trans (congrArg some (haltList_wrapTM_eq tmL y₀
          (List.map tmL.inputAlphabet.invFun (eaList.encode y₀))).symm)
        dsimp only [c4, c5]
        rw [hLπ]
        exact h'
    let h5 : StateTransition.EvalsTo (wrapTM tmL y₀).step c4 (some c5) :=
      ⟨inp.length + 1, h5eq⟩
    let h12 := StateTransition.EvalsTo.trans (wrapTM tmL y₀).step c0 c1 (some c2) h1 h2
    let h123 := StateTransition.EvalsTo.trans (wrapTM tmL y₀).step c0 c2 (some c3) h12 h3
    let h1234 := StateTransition.EvalsTo.trans (wrapTM tmL y₀).step c0 c3 (some c4) h123 h4
    let htot := StateTransition.EvalsTo.trans (wrapTM tmL y₀).step c0 c4 (some c5) h1234 h5
    refine ⟨⟨htot.steps, ?_⟩, ?_⟩
    · exact (congrArg (fun c => (flip bind (wrapTM tmL y₀).step)^[htot.steps] (some c))
        (initList_wrapTM_eq tmL y₀ inp)).trans htot.evals_in_steps
    · have hsteps : htot.steps = 3 * inp.length + 4 + hLrun.steps := by
        change (inp.length + 1) + (1 + (hLrun.steps + ((inp.length + 1) + (inp.length + 1)))) = _
        omega
      have hbound : hLrun.steps ≤ tmL.time.eval (eaList.encode π).length := hLrun.steps_le_m
      have heval :
          (Polynomial.C 3 * Polynomial.X + Polynomial.C 4 + tmL.time).eval
            (eaList.encode π).length =
          3 * (eaList.encode π).length + 4 + tmL.time.eval (eaList.encode π).length := by
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      rw [hsteps, hinp_len, heval]
      omega

/-- If `L : List Bool → Bool` is polynomial-time computable, then for any fixed `y₀`,
the conditional map `fun π => if L π then π else y₀` is polynomial-time computable. -/
theorem isPolyTime_ite_id_const (hL : IsPolyTime L) (y₀ : List Bool) :
    IsPolyTime (fun π : List Bool => if L π then π else y₀) := by
  rcases hL with ⟨tmL⟩
  exact ⟨wrapPolyTime tmL y₀⟩

end Wrapper

/-- Strengthened version of `sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP`
without the redundant `(hne : ∃ y, L y = true)` hypothesis. -/
theorem sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP_strong (h : P = NP)
    (L : DecisionProblem) (hL : IsCompleteFor NP L) :
    ∃ P : List Bool → List Bool, IsPOptimalProofSystem L P := by
  rcases hL.nonempty_of_NP with ⟨y₀, hy₀⟩
  have hLP : L ∈ P := h ▸ hL.1
  refine ⟨fun π => if L π then π else y₀, ?_, ?_⟩
  · refine ⟨isPolyTime_ite_id_const hLP y₀, fun y => ?_⟩
    constructor
    · intro hy
      exact ⟨y, by simp [hy]⟩
    · rintro ⟨π, rfl⟩
      by_cases hπ : L π = true
      · simp [hπ]
      · simp [hπ, hy₀]
  · intro Q hQ
    refine ⟨Q, hQ.1, fun π => ?_⟩
    have hLQ : L (Q π) = true := (hQ.2 (Q π)).mpr ⟨π, rfl⟩
    simp [hLQ]

/-- Direct contrapositive: if an `NP`-complete decision problem admits no p-optimal proof system,
then `P ≠ NP`. -/
theorem sat_no_p_optimal_proof_system.variants.P_ne_NP_of_no_p_optimal
    (L : DecisionProblem) (hL : IsCompleteFor NP L)
    (hno : ¬ ∃ P : List Bool → List Bool, IsPOptimalProofSystem L P) :
    P ≠ NP :=
  fun h => hno (sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP_strong h L hL)

#print axioms ComplexityTheory.isPolyTime_const
#print axioms ComplexityTheory.isPolyTime_not
#print axioms ComplexityTheory.P_closed_compl
#print axioms PudlakFiniteDomain.const_true_mem_NP
#print axioms PudlakFiniteDomain.IsCompleteFor.nonempty_of_NP
#print axioms PudlakFiniteDomain.isPolyTime_ite_id_const
#print axioms PudlakFiniteDomain.sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP_strong
#print axioms PudlakFiniteDomain.sat_no_p_optimal_proof_system.variants.P_ne_NP_of_no_p_optimal

end PudlakFiniteDomain
