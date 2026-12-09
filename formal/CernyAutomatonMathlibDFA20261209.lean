import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Fin

/-!
# Mathlib DFA Formalization of the Cerny Extremal Automaton Family C_n (All n >= 2)

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Date: 2026-12-09
Upstream target: google-deepmind/formal-conjectures
  - FormalConjecturesForMathlib/Computability/DFA.lean
  - FormalConjectures/Wikipedia/CernyConjecture.lean (0 open PRs as of 2026-12-09)

## Honest Scope (KURAL-3 / KANIT KURALI-b)
- WHAT THIS FILE PROVES (universally for ALL n : Nat with 2 <= n, using Mathlib's `DFA`
  and the exact `DFA.IsSynchronizingWord` / `DFA.IsSynchronizing` predicates from
  `FormalConjecturesForMathlib/Computability/DFA.lean`, zero `sorryAx`):
  1. `cernyWord_length`: For every `n >= 2`, `(cernyWord n).length = (Fintype.card (Fin n) - 1) ^ 2`.
  2. `cernyDFA_isSynchronizingWord`: For every `n >= 2`, `cernyWord n` synchronizes `cernyDFA n hn`
     (every state `q : Fin n` evaluates under `evalFrom` to state `⟨1, _⟩`).
  3. `cernyDFA_isSynchronizing`: For every `n >= 2`, `cernyDFA n hn` is synchronizing.
- WHAT THIS FILE DOES NOT PROVE:
  It proves the universal `(n - 1)^2` synchronizing upper bound on the extremal Cerny family `C_n`
  in Mathlib's `DFA` interface. It does NOT prove the open Cerny Conjecture for arbitrary
  synchronizing DFAs, nor Shitov's `0.1654 n^3` upper bound, nor the lower bound that no shorter
  word synchronizes `C_n`.
-/

namespace CernyMathlibDFA20261209

/-- Exact upstream predicate from `FormalConjecturesForMathlib/Computability/DFA.lean`. -/
def IsSynchronizingWord {α σ : Type*} (M : DFA α σ) (w : List α) : Prop :=
  ∃ p : σ, ∀ q : σ, M.evalFrom q w = p

/-- Exact upstream predicate from `FormalConjecturesForMathlib/Computability/DFA.lean`. -/
def IsSynchronizing {α σ : Type*} (M : DFA α σ) : Prop :=
  ∃ w : List α, IsSynchronizingWord M w

/-- Transition function of the Cerny automaton C_n on `Fin n` over alphabet `Bool`:
    `false` acts as the cyclic shift `x ↦ (x + 1) mod n`,
    `true` merges `0 ↦ 1` and fixes all other states. -/
def cernyStep (n : ℕ) (hn : 2 ≤ n) (x : Fin n) : Bool → Fin n
  | false => ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  | true => if x.val = 0 then ⟨1, by omega⟩ else x

/-- The Cerny automaton `C_n` as a Mathlib `DFA Bool (Fin n)`. -/
def cernyDFA (n : ℕ) (hn : 2 ≤ n) : DFA Bool (Fin n) where
  step := cernyStep n hn
  start := ⟨0, by omega⟩
  accept := Set.univ

/-- One Cerny synchronizing block `a^{n-1} b`. -/
def cernyBlock (n : ℕ) : List Bool :=
  List.replicate (n - 1) false ++ [true]

/-- Repeat a word `k` times. -/
def repWord (w : List Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => w ++ repWord w k

theorem repWord_length (w : List Bool) (k : ℕ) :
    (repWord w k).length = k * w.length := by
  induction k with
  | zero => simp [repWord]
  | succ k ih =>
    simp [repWord, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

/-- The explicit Cerny synchronizing word `w_n = b (a^{n-1} b)^{n-2}`. -/
def cernyWord (n : ℕ) : List Bool :=
  true :: repWord (cernyBlock n) (n - 2)

/-- Universal length theorem matching `CernyConjecture.lean`'s `(Fintype.card σ - 1) ^ 2`. -/
theorem cernyWord_length (n : ℕ) (hn : 2 ≤ n) :
    (cernyWord n).length = (Fintype.card (Fin n) - 1) ^ 2 := by
  rw [Fintype.card_fin]
  simp only [cernyWord, cernyBlock, List.length_cons, List.length_nil,
             repWord_length, List.length_append, List.length_replicate, sq]
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k =>
      have h1 : k + 1 + 1 - 2 = k := by omega
      have h2 : k + 1 + 1 - 1 + (0 + 1) = k + 2 := by omega
      have h3 : k + 1 + 1 - 1 = k + 1 := by omega
      rw [h1, h2, h3, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega

theorem evalFrom_replicate_false (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (x : Fin n) :
    ((cernyDFA n hn).evalFrom x (List.replicate k false)).val = (x.val + k) % n := by
  induction k generalizing x with
  | zero =>
    simp [DFA.evalFrom_nil, Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    simp only [List.replicate_succ, DFA.evalFrom_cons]
    have hstep : (cernyDFA n hn).step x false = ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := rfl
    rw [hstep, ih]
    simp only [Nat.mod_add_mod]
    congr 1
    omega

theorem evalFrom_a_pred (n : ℕ) (hn : 2 ≤ n) (x : Fin n) (hx1 : 1 ≤ x.val) :
    ((cernyDFA n hn).evalFrom x (List.replicate (n - 1) false)).val = x.val - 1 := by
  rw [evalFrom_replicate_false n hn (n - 1) x]
  have hlt := x.isLt
  have heq : x.val + (n - 1) = (x.val - 1) + n := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem evalFrom_cernyBlock (n : ℕ) (hn : 2 ≤ n) (x : Fin n) (hx1 : 1 ≤ x.val) :
    ((cernyDFA n hn).evalFrom x (cernyBlock n)).val = if x.val = 1 then 1 else x.val - 1 := by
  simp only [cernyBlock, DFA.evalFrom_of_append, DFA.evalFrom_singleton]
  set y := (cernyDFA n hn).evalFrom x (List.replicate (n - 1) false)
  have hy : y.val = x.val - 1 := evalFrom_a_pred n hn x hx1
  change (cernyStep n hn y true).val = _
  unfold cernyStep
  by_cases h1 : x.val = 1
  · have hy0 : y.val = 0 := by omega
    simp [h1, hy0]
  · have hy0 : y.val ≠ 0 := by omega
    simp only [hy0, ↓reduceIte]
    simp [h1, hy]

theorem evalFrom_rep_cernyBlock (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (x : Fin n) (hx1 : 1 ≤ x.val) :
    ((cernyDFA n hn).evalFrom x (repWord (cernyBlock n) k)).val =
      if x.val ≤ k + 1 then 1 else x.val - k := by
  induction k generalizing x with
  | zero =>
    simp only [repWord, DFA.evalFrom_nil, Nat.sub_zero]
    split_ifs with h
    · omega
    · rfl
  | succ k ih =>
    simp only [repWord, DFA.evalFrom_of_append]
    set y := (cernyDFA n hn).evalFrom x (cernyBlock n)
    have hy : y.val = if x.val = 1 then 1 else x.val - 1 := evalFrom_cernyBlock n hn x hx1
    have hy1 : 1 ≤ y.val := by
      split_ifs at hy with h1 <;> omega
    rw [ih y hy1, hy]
    split_ifs <;> omega

/-- Main Theorem: For every `n >= 2`, `cernyWord n` is a synchronizing word for `cernyDFA n hn`
    in Mathlib's `DFA` interface, sending every state to `⟨1, _⟩`. -/
theorem cernyDFA_isSynchronizingWord (n : ℕ) (hn : 2 ≤ n) :
    IsSynchronizingWord (cernyDFA n hn) (cernyWord n) := by
  refine ⟨⟨1, by omega⟩, fun q => ?_⟩
  apply Fin.ext
  simp only [cernyWord, DFA.evalFrom_cons]
  set y := (cernyDFA n hn).step q true
  have hy1 : 1 ≤ y.val := by
    change 1 ≤ (cernyStep n hn q true).val
    by_cases h0 : q.val = 0
    · simp [cernyStep, h0]
    · simp only [cernyStep, h0, ↓reduceIte]
      omega
  rw [evalFrom_rep_cernyBlock n hn (n - 2) y hy1]
  have hlt := y.isLt
  have hle : y.val ≤ n - 2 + 1 := by omega
  simp [hle]

/-- Corollary: `cernyDFA n hn` is synchronizing for all `n >= 2`. -/
theorem cernyDFA_isSynchronizing (n : ℕ) (hn : 2 ≤ n) :
    IsSynchronizing (cernyDFA n hn) :=
  ⟨cernyWord n, cernyDFA_isSynchronizingWord n hn⟩

/-- Combined tightness witness matching `CernyConjecture.lean`'s exact bound `(card σ - 1)^2`. -/
theorem cernyDFA_exists_sync_word_eq_sq (n : ℕ) (hn : 2 ≤ n) :
    ∃ w : List Bool,
      IsSynchronizingWord (cernyDFA n hn) w ∧
      w.length = (Fintype.card (Fin n) - 1) ^ 2 :=
  ⟨cernyWord n, cernyDFA_isSynchronizingWord n hn, cernyWord_length n hn⟩

end CernyMathlibDFA20261209

#print axioms CernyMathlibDFA20261209.cernyWord_length
#print axioms CernyMathlibDFA20261209.cernyDFA_isSynchronizingWord
#print axioms CernyMathlibDFA20261209.cernyDFA_isSynchronizing
#print axioms CernyMathlibDFA20261209.cernyDFA_exists_sync_word_eq_sq
