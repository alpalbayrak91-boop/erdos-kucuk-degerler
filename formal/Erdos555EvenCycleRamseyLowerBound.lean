-- SPDX-License-Identifier: MIT
/-!
# Erdos Problem #555: Universal Multicolour Lower Bound and Exact k=1 Value for R_k(C_{2n})

Upstream target:
  https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/555.lean
  (blob sha: 1d775bb0bdc5289697847b0014e522b4311c70f8)

WHAT THIS FILE PROVES (universal, zero sorry, zero native_decide, pure Lean 4 Init):
1. `fin_not_injective_of_lt`: constructive pigeonhole principle on `Fin a -> Fin b` for `b < a`.
2. `erdos_555_one_color_exact`: for all `n >= 2`, `IsEvenCycleRamseyNumber 1 n (2 * n)` (i.e. R_1(C_{2n}) = 2n).
3. `erdos_555_lower_bound_coloring`: for all `k >= 1`, `n >= 2`, and `m <= (k + 1) * n - k`,
   there exists a symmetric k-edge-colouring of K_m containing no monochromatic C_{2n}
   (block-max construction: block 0 of size 2n-1, blocks 1..k-1 of size n-1).
4. `erdos_555_lower_bound`: for all `k >= 1`, `n >= 2`, `r`,
   `IsEvenCycleRamseyNumber k n r -> (k + 1) * n - k + 1 <= r`.
5. `erdos_555_answer_lower_bound`, `erdos_555_answer_one_color`, `erdos_555_answer_two_color_lower`:
   direct consequences for any `R` satisfying `EvenCycleRamseyFunction R`, including
   Rosta (1973) / Faudree-Schelp (1974) lower bound `3 * n - 1 <= R 2 n`.
6. `erdos_555_k2_n2_lower_bound_6`: explicit C_5/C_5-complement 2-colouring of K_5
   showing `6 <= r` for `IsEvenCycleRamseyNumber 2 2 r` (finite witness using `decide` on Fin 5).

WHAT THIS FILE DOES NOT PROVE:
- Does NOT solve the open general formula `erdos_555` for arbitrary k, n.
- Does NOT prove upper bounds (e.g. R_2(C_{2n}) <= 3n - 1 for n >= 3 or general k upper bounds).
- Defines `IsLeast` locally (definitionally identical to `Mathlib.Order.Bounds.Defs.IsLeast`)
  to remain Mathlib-free for fast kernel verification.
-/

namespace Erdos555

/-- Local copy of `IsLeast` matching `Mathlib.Order.Bounds.Defs.IsLeast` definitionally. -/
def IsLeast (S : Nat -> Prop) (r : Nat) : Prop :=
  S r ∧ ∀ m, S m -> r ≤ m

/-- A symmetric edge-colouring of the complete graph on `m` vertices with `k` colours.
    Verbatim match to `FormalConjectures/ErdosProblems/555.lean`. -/
structure EdgeColoring (m k : Nat) where
  color : Fin m -> Fin m -> Fin k
  symm : ∀ u v : Fin m, color u v = color v u

/-- The adjacency relation of the cycle `C_{2n}` on vertices `0, ..., 2n - 1`.
    Verbatim match to `FormalConjectures/ErdosProblems/555.lean`. -/
def EvenCycleAdj (n : Nat) (u v : Fin (2 * n)) : Prop :=
  (u.val + 1) % (2 * n) = v.val ∨ (v.val + 1) % (2 * n) = u.val

/-- A monochromatic copy of a graph with adjacency predicate `Adj`.
    Verbatim match to `FormalConjectures/ErdosProblems/555.lean`. -/
def ContainsMonochromaticCopy {v m k : Nat}
    (Adj : Fin v -> Fin v -> Prop) (χ : EdgeColoring m k) : Prop :=
  ∃ emb : Fin v -> Fin m,
    Function.Injective emb ∧
      ∃ c : Fin k,
        ∀ a b : Fin v, Adj a b -> χ.color (emb a) (emb b) = c

/-- The natural number `r` is the Ramsey number `R_k(C_{2n})`, where `n >= 2`.
    Verbatim match to `FormalConjectures/ErdosProblems/555.lean`. -/
def IsEvenCycleRamseyNumber (k n r : Nat) : Prop :=
  2 ≤ n ∧
    IsLeast
      (fun m : Nat =>
        ∀ χ : EdgeColoring m k, ContainsMonochromaticCopy (EvenCycleAdj n) χ)
      r

/-- A function giving `R_k(C_{2n})` for every `k >= 1` and `n >= 2`.
    Verbatim match to `FormalConjectures/ErdosProblems/555.lean`. -/
def EvenCycleRamseyFunction (R : Nat -> Nat -> Nat) : Prop :=
  ∀ k n : Nat, 1 ≤ k -> 2 ≤ n -> IsEvenCycleRamseyNumber k n (R k n)

/-- Constructive pigeonhole principle: no injection `Fin a -> Fin b` when `b < a`. -/
theorem fin_not_injective_of_lt : ∀ {b a : Nat}, b < a -> ∀ f : Fin a -> Fin b, ¬ Function.Injective f
  | 0, a, hlt, f, _ => Fin.elim0 (f ⟨0, hlt⟩)
  | b + 1, a, hlt, f, hinj => by
    let last : Fin a := ⟨a - 1, by omega⟩
    let y : Fin (b + 1) := f last
    let g : Fin (a - 1) -> Fin b := fun i =>
      let x := f ⟨i.val, by omega⟩
      if hx : x.val < y.val then
        ⟨x.val, by omega⟩
      else
        ⟨x.val - 1, by
          have hne : x ≠ y := fun h => by
            have heq := hinj h
            have hval : (⟨i.val, by omega⟩ : Fin a).val = last.val := congrArg Fin.val heq
            dsimp only [last] at hval
            omega
          have hvalne : x.val ≠ y.val := fun h => hne (Fin.ext h)
          omega⟩
    have hginj : Function.Injective g := by
      intro i j hij
      have hval : (g i).val = (g j).val := congrArg Fin.val hij
      dsimp only [g] at hval
      have hne_i : (f ⟨i.val, by omega⟩).val ≠ y.val := fun h => by
        have heq := hinj (Fin.ext h)
        have hv : (⟨i.val, by omega⟩ : Fin a).val = last.val := congrArg Fin.val heq
        dsimp only [last] at hv
        omega
      have hne_j : (f ⟨j.val, by omega⟩).val ≠ y.val := fun h => by
        have heq := hinj (Fin.ext h)
        have hv : (⟨j.val, by omega⟩ : Fin a).val = last.val := congrArg Fin.val heq
        dsimp only [last] at hv
        omega
      split at hval <;> split at hval <;> simp only at hval
      · have heq : (⟨i.val, by omega⟩ : Fin a) = ⟨j.val, by omega⟩ := hinj (Fin.ext hval)
        exact Fin.ext (Fin.mk.inj heq)
      · omega
      · omega
      · have hfeq : (f ⟨i.val, by omega⟩).val = (f ⟨j.val, by omega⟩).val := by omega
        have heq : (⟨i.val, by omega⟩ : Fin a) = ⟨j.val, by omega⟩ := hinj (Fin.ext hfeq)
        exact Fin.ext (Fin.mk.inj heq)
    exact fin_not_injective_of_lt (b := b) (a := a - 1) (by omega) g hginj

/-- Exact 1-colour Ramsey number: `R_1(C_{2n}) = 2n` for all `n >= 2`. -/
theorem erdos_555_one_color_exact (n : Nat) (hn : 2 ≤ n) :
    IsEvenCycleRamseyNumber 1 n (2 * n) := by
  refine ⟨hn, ?_, ?_⟩
  · intro χ
    refine ⟨id, fun _ _ h => h, ⟨0, by omega⟩, ?_⟩
    intro a b _
    exact Fin.ext (by omega)
  · intro m hm
    by_cases hlt : m < 2 * n
    · exfalso
      let χ : EdgeColoring m 1 := ⟨fun _ _ => ⟨0, by omega⟩, fun _ _ => rfl⟩
      obtain ⟨emb, hinj, _⟩ := hm χ
      exact fin_not_injective_of_lt hlt emb hinj
    · omega

/-- Arithmetic helper: `(k - 1) * (n - 1) + (2 * n - 1) = (k + 1) * n - k` for `k >= 1, n >= 2`. -/
private theorem block_budget_eq (k n : Nat) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (k - 1) * (n - 1) + (2 * n - 1) = (k + 1) * n - k := by
  cases k with
  | zero => omega
  | succ k' =>
    cases n with
    | zero => omega
    | succ n' =>
      simp only [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_succ]
      omega

/-- Block assignment for the universal k-colouring on `m <= (k + 1) * n - k` vertices:
    Block 0 has size `2n - 1`; blocks `1, ..., k - 1` each have size `n - 1`. -/
def blockOf (k n m : Nat) (hk : 1 ≤ k) (hn : 2 ≤ n) (hm : m ≤ (k + 1) * n - k)
    (v : Fin m) : Fin k :=
  if h0 : v.val < 2 * n - 1 then
    ⟨0, by omega⟩
  else
    ⟨1 + (v.val - (2 * n - 1)) / (n - 1), by
      have hmul := block_budget_eq k n hk hn
      have hvlt : v.val < m := v.isLt
      have h1 : v.val - (2 * n - 1) < (n - 1) * (k - 1) := by
        rw [Nat.mul_comm (n - 1) (k - 1)]
        omega
      have hdiv : (v.val - (2 * n - 1)) / (n - 1) < k - 1 :=
        Nat.div_lt_of_lt_mul h1
      omega⟩

/-- The symmetric block-max k-edge-colouring of K_m. -/
def blockMaxColoring (k n m : Nat) (hk : 1 ≤ k) (hn : 2 ≤ n) (hm : m ≤ (k + 1) * n - k) :
    EdgeColoring m k where
  color u v := ⟨max (blockOf k n m hk hn hm u).val (blockOf k n m hk hn hm v).val, by
    have hu := (blockOf k n m hk hn hm u).isLt
    have hv := (blockOf k n m hk hn hm v).isLt
    omega⟩
  symm u v := by
    apply Fin.ext
    exact Nat.max_comm _ _

/-- Arithmetic helper: `c * d = (c - 1) * d + d` for `c >= 1`. -/
private theorem mul_pred_add (c d : Nat) (hc : 1 ≤ c) : c * d = (c - 1) * d + d := by
  cases c with
  | zero => omega
  | succ c' => simp only [Nat.add_sub_cancel, Nat.succ_mul]

/-- Universal lower-bound colouring: for all `k >= 1`, `n >= 2`, `m <= (k + 1) * n - k`,
    `blockMaxColoring` contains no monochromatic copy of `C_{2n}`. -/
theorem erdos_555_lower_bound_coloring (k n m : Nat)
    (hk : 1 ≤ k) (hn : 2 ≤ n) (hm : m ≤ (k + 1) * n - k) :
    ∃ χ : EdgeColoring m k, ¬ ContainsMonochromaticCopy (EvenCycleAdj n) χ := by
  refine ⟨blockMaxColoring k n m hk hn hm, ?_⟩
  rintro ⟨emb, hinj, c, hmono⟩
  by_cases hc0 : c.val = 0
  · -- Colour 0 edges stay inside Block 0 of size `2n - 1 < 2n`.
    have hall0 : ∀ i : Fin (2 * n), (emb i).val < 2 * n - 1 := by
      intro i
      let j : Fin (2 * n) := ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
      have hadj : EvenCycleAdj n i j := Or.inl rfl
      have hcol := congrArg Fin.val (hmono i j hadj)
      dsimp only [blockMaxColoring] at hcol
      have hbi : (blockOf k n m hk hn hm (emb i)).val = 0 := by omega
      unfold blockOf at hbi
      split at hbi
      · assumption
      · simp at hbi
    let f : Fin (2 * n) -> Fin (2 * n - 1) := fun i => ⟨(emb i).val, hall0 i⟩
    have hfinj : Function.Injective f := by
      intro i j hij
      have hval : (f i).val = (f j).val := congrArg Fin.val hij
      dsimp only [f] at hval
      exact hinj (Fin.ext hval)
    exact fin_not_injective_of_lt (by omega) f hfinj
  · -- Colour c >= 1 requires at least one endpoint of every edge to lie in Block c (size n - 1 < n).
    have hcover : ∀ t : Fin n,
        (blockOf k n m hk hn hm (emb ⟨2 * t.val, by omega⟩)).val = c.val ∨
        (blockOf k n m hk hn hm (emb ⟨2 * t.val + 1, by omega⟩)).val = c.val := by
      intro t
      have hadj : EvenCycleAdj n ⟨2 * t.val, by omega⟩ ⟨2 * t.val + 1, by omega⟩ := by
        left
        simp only
        exact Nat.mod_eq_of_lt (by omega)
      have hcol := congrArg Fin.val (hmono ⟨2 * t.val, by omega⟩ ⟨2 * t.val + 1, by omega⟩ hadj)
      dsimp only [blockMaxColoring] at hcol
      omega
    have hrange : ∀ w : Fin m, (blockOf k n m hk hn hm w).val = c.val ->
        (2 * n - 1) + (c.val - 1) * (n - 1) ≤ w.val ∧
        w.val < (2 * n - 1) + c.val * (n - 1) := by
      intro w hw
      unfold blockOf at hw
      split at hw
      · simp at hw; omega
      · rename_i hge
        simp only at hw
        have hq : (w.val - (2 * n - 1)) / (n - 1) = c.val - 1 := by omega
        have hmod := Nat.div_add_mod (w.val - (2 * n - 1)) (n - 1)
        have hlt := Nat.mod_lt (w.val - (2 * n - 1)) (by omega : 0 < n - 1)
        rw [hq, Nat.mul_comm] at hmod
        have hmul_step := mul_pred_add c.val (n - 1) (by omega)
        omega
    let pickIdx : Fin n -> Fin (2 * n) := fun t =>
      if (blockOf k n m hk hn hm (emb ⟨2 * t.val, by omega⟩)).val = c.val then
        ⟨2 * t.val, by omega⟩
      else
        ⟨2 * t.val + 1, by omega⟩
    have hpick_block : ∀ t : Fin n, (blockOf k n m hk hn hm (emb (pickIdx t))).val = c.val := by
      intro t
      dsimp only [pickIdx]
      split
      · assumption
      · rename_i hne
        rcases hcover t with h1 | h2
        · exact absurd h1 hne
        · exact h2
    let g : Fin n -> Fin (n - 1) := fun t =>
      ⟨(emb (pickIdx t)).val - ((2 * n - 1) + (c.val - 1) * (n - 1)), by
        have hr := hrange (emb (pickIdx t)) (hpick_block t)
        have hmul_step := mul_pred_add c.val (n - 1) (by omega)
        omega⟩
    have hginj : Function.Injective g := by
      intro t1 t2 ht
      have hr1 := hrange (emb (pickIdx t1)) (hpick_block t1)
      have hr2 := hrange (emb (pickIdx t2)) (hpick_block t2)
      have hval : (g t1).val = (g t2).val := congrArg Fin.val ht
      dsimp only [g] at hval
      have hemb_eq : emb (pickIdx t1) = emb (pickIdx t2) := Fin.ext (by omega)
      have hidx_eq : pickIdx t1 = pickIdx t2 := hinj hemb_eq
      have hidx_val : (pickIdx t1).val = (pickIdx t2).val := congrArg Fin.val hidx_eq
      dsimp only [pickIdx] at hidx_val
      split at hidx_val <;> split at hidx_val <;> simp only at hidx_val <;> exact Fin.ext (by omega)
    exact fin_not_injective_of_lt (by omega) g hginj

/-- Universal Ramsey lower bound: `R_k(C_{2n}) >= (k + 1) * n - k + 1` for all `k >= 1, n >= 2`. -/
theorem erdos_555_lower_bound (k n r : Nat) (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hr : IsEvenCycleRamseyNumber k n r) : (k + 1) * n - k + 1 ≤ r := by
  by_cases hle : r ≤ (k + 1) * n - k
  · exfalso
    obtain ⟨χ, hno⟩ := erdos_555_lower_bound_coloring k n r hk hn hle
    exact hno (hr.2.1 χ)
  · omega

/-- Consequence for any `EvenCycleRamseyFunction`: universal lower bound for all `k >= 1, n >= 2`. -/
theorem erdos_555_answer_lower_bound (R : Nat -> Nat -> Nat)
    (hR : EvenCycleRamseyFunction R) (k n : Nat) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (k + 1) * n - k + 1 ≤ R k n :=
  erdos_555_lower_bound k n (R k n) hk hn (hR k n hk hn)

/-- Consequence for any `EvenCycleRamseyFunction`: exact value `R 1 n = 2 * n` for all `n >= 2`. -/
theorem erdos_555_answer_one_color (R : Nat -> Nat -> Nat)
    (hR : EvenCycleRamseyFunction R) (n : Nat) (hn : 2 ≤ n) :
    R 1 n = 2 * n := by
  have h1 := hR 1 n (by omega) hn
  have h2 := erdos_555_one_color_exact n hn
  have hle1 : R 1 n ≤ 2 * n := h1.2.2 (2 * n) h2.2.1
  have hle2 : 2 * n ≤ R 1 n := h2.2.2 (R 1 n) h1.2.1
  omega

/-- Consequence for `k = 2`: Rosta (1973) / Faudree-Schelp (1974) lower bound `3n - 1 <= R 2 n`. -/
theorem erdos_555_answer_two_color_lower (R : Nat -> Nat -> Nat)
    (hR : EvenCycleRamseyFunction R) (n : Nat) (hn : 2 ≤ n) :
    3 * n - 1 ≤ R 2 n := by
  have h := erdos_555_answer_lower_bound R hR 2 n (by omega) hn
  omega

/-- Explicit C_5 / C_5-complement 2-colouring of K_5 avoiding monochromatic C_4 (finite witness). -/
def pentagonColoring : EdgeColoring 5 2 where
  color u v :=
    if (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val then ⟨0, by omega⟩ else ⟨1, by omega⟩
  symm u v := by
    by_cases h : (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
    · have h' : (v.val + 1) % 5 = u.val ∨ (u.val + 1) % 5 = v.val := h.symm
      simp [h, h']
    · have h' : ¬ ((v.val + 1) % 5 = u.val ∨ (u.val + 1) % 5 = v.val) := fun x => h x.symm
      simp [h, h']

/-- Finite witness: `R_2(C_4) >= 6` (since K_5 decomposes into two C_5's, neither containing C_4). -/
theorem erdos_555_k2_n2_lower_bound_6 (r : Nat) (hr : IsEvenCycleRamseyNumber 2 2 r) : 6 ≤ r := by
  by_cases hle : r ≤ 5
  · exfalso
    let χ : EdgeColoring r 2 :=
      ⟨fun u v => pentagonColoring.color ⟨u.val, by omega⟩ ⟨v.val, by omega⟩,
       fun u v => pentagonColoring.symm ⟨u.val, by omega⟩ ⟨v.val, by omega⟩⟩
    obtain ⟨emb, hinj, c, hmono⟩ := hr.2.1 χ
    let a0 : Fin 5 := ⟨(emb ⟨0, by omega⟩).val, by omega⟩
    let a1 : Fin 5 := ⟨(emb ⟨1, by omega⟩).val, by omega⟩
    let a2 : Fin 5 := ⟨(emb ⟨2, by omega⟩).val, by omega⟩
    let a3 : Fin 5 := ⟨(emb ⟨3, by omega⟩).val, by omega⟩
    have h01 : a0 ≠ a1 := fun h => by
      have hv : a0.val = a1.val := congrArg Fin.val h
      have heq := hinj (Fin.ext hv); simp at heq
    have h02 : a0 ≠ a2 := fun h => by
      have hv : a0.val = a2.val := congrArg Fin.val h
      have heq := hinj (Fin.ext hv); simp at heq
    have h03 : a0 ≠ a3 := fun h => by
      have hv : a0.val = a3.val := congrArg Fin.val h
      have heq := hinj (Fin.ext hv); simp at heq
    have h12 : a1 ≠ a2 := fun h => by
      have hv : a1.val = a2.val := congrArg Fin.val h
      have heq := hinj (Fin.ext hv); simp at heq
    have h13 : a1 ≠ a3 := fun h => by
      have hv : a1.val = a3.val := congrArg Fin.val h
      have heq := hinj (Fin.ext hv); simp at heq
    have h23 : a2 ≠ a3 := fun h => by
      have hv : a2.val = a3.val := congrArg Fin.val h
      have heq := hinj (Fin.ext hv); simp at heq
    have hc01 : pentagonColoring.color a0 a1 = c := hmono ⟨0, by omega⟩ ⟨1, by omega⟩ (Or.inl (by simp))
    have hc12 : pentagonColoring.color a1 a2 = c := hmono ⟨1, by omega⟩ ⟨2, by omega⟩ (Or.inl (by simp))
    have hc23 : pentagonColoring.color a2 a3 = c := hmono ⟨2, by omega⟩ ⟨3, by omega⟩ (Or.inl (by simp))
    have hc30 : pentagonColoring.color a3 a0 = c := hmono ⟨3, by omega⟩ ⟨0, by omega⟩ (Or.inl (by simp))
    have hcheck : ∀ x0 x1 x2 x3 : Fin 5, ∀ col : Fin 2,
        x0 ≠ x1 -> x0 ≠ x2 -> x0 ≠ x3 -> x1 ≠ x2 -> x1 ≠ x3 -> x2 ≠ x3 ->
        pentagonColoring.color x0 x1 = col ->
        pentagonColoring.color x1 x2 = col ->
        pentagonColoring.color x2 x3 = col ->
        pentagonColoring.color x3 x0 = col -> False := by decide
    exact hcheck a0 a1 a2 a3 c h01 h02 h03 h12 h13 h23 hc01 hc12 hc23 hc30
  · omega

#print axioms fin_not_injective_of_lt
#print axioms erdos_555_one_color_exact
#print axioms erdos_555_lower_bound_coloring
#print axioms erdos_555_lower_bound
#print axioms erdos_555_answer_lower_bound
#print axioms erdos_555_answer_one_color
#print axioms erdos_555_answer_two_color_lower
#print axioms erdos_555_k2_n2_lower_bound_6

end Erdos555
