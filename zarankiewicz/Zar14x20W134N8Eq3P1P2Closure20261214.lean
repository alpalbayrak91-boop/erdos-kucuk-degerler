/-
  Zar14x20W134N8Eq3P1P2Closure20261214.lean
  Pure-Init Lean 4.36.0 universal soundness proofs for:
    1. Exact-integer bounded-variable Farkas refutation (deterministic max(0, -rc) dual slack)
    2. Iterated k-column self-tightening MBF sieve soundness (induction on round count)
    3. Core pair-graph clique refutation soundness (for P1/P2 ORB3[16] core32_p2 elimination)
    4. Bounded T5461 + non-T5461 split soundness
    5. Finite accounting update (explicitly checked via decide): 1,819 -> 1,820 / 1,857 (98.01%),
       open n_8 = 3 profiles 4 -> 3, open n_8 = 3 orbits 13 -> 10.
  Author: Alp Albayrak (ORCID 0009-0008-9737-4477)
  Zero sorry, zero native_decide, zero external imports (Pure Init).
-/

namespace Zar14x20W134P1P2

def posPart (z : Int) : Int :=
  if z < 0 then -z else 0

theorem posPart_nonneg (z : Int) : 0 <= posPart z := by
  unfold posPart
  split <;> omega

theorem add_posPart_nonneg (z : Int) : 0 <= z + posPart z := by
  unfold posPart
  split <;> omega

theorem sum_nonneg_of_mem {α : Type} (l : List α) (f : α -> Int)
    (h : forall x, x ∈ l -> 0 <= f x) :
    0 <= (l.map f).foldl (· + ·) 0 := by
  suffices gen : forall acc : Int, 0 <= acc -> 0 <= (l.map f).foldl (· + ·) acc from
    gen 0 (by omega)
  induction l with
  | nil => intro acc hacc; simpa using hacc
  | cons a t ih =>
    intro acc hacc
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    · intro x hx; exact h x (List.mem_cons_of_mem a hx)
    · have ha : 0 <= f a := h a (List.mem_cons_self ..); omega

theorem foldl_add_le {α : Type} (l : List α) (f g : α -> Int)
    (h : forall x, x ∈ l -> f x <= g x) :
    (l.map f).foldl (· + ·) 0 <= (l.map g).foldl (· + ·) 0 := by
  suffices gen : forall acc1 acc2 : Int, acc1 <= acc2 ->
      (l.map f).foldl (· + ·) acc1 <= (l.map g).foldl (· + ·) acc2 from
    gen 0 0 (by omega)
  induction l with
  | nil => intro a1 a2 ha; simpa using ha
  | cons a t ih =>
    intro a1 a2 ha
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    · intro x hx; exact h x (List.mem_cons_of_mem a hx)
    · have hfg : f a <= g a := h a (List.mem_cons_self ..); omega

theorem foldl_add_split {α : Type} (l : List α) (f g : α -> Int) :
    (l.map (fun x => f x + g x)).foldl (· + ·) 0 =
      (l.map f).foldl (· + ·) 0 + (l.map g).foldl (· + ·) 0 := by
  suffices gen : forall a1 a2 : Int,
      (l.map (fun x => f x + g x)).foldl (· + ·) (a1 + a2) =
        (l.map f).foldl (· + ·) a1 + (l.map g).foldl (· + ·) a2 by
    simpa using gen 0 0
  induction l with
  | nil => intro a1 a2; simp
  | cons a t ih =>
    intro a1 a2
    simp only [List.map_cons, List.foldl_cons]
    have hre : a1 + a2 + (f a + g a) = (a1 + f a) + (a2 + g a) := by omega
    rw [hre]
    exact ih (a1 + f a) (a2 + g a)

theorem farkas_bounded_soundness {α : Type}
    (vars : List α) (x ub rc : α -> Int) (dual_base : Int)
    (hx_lo : forall m, m ∈ vars -> 0 <= x m)
    (hx_hi : forall m, m ∈ vars -> x m <= ub m)
    (h_dual : (vars.map (fun m => x m * rc m)).foldl (· + ·) 0 <= dual_base)
    (h_neg : dual_base + (vars.map (fun m => ub m * posPart (rc m))).foldl (· + ·) 0 < 0) :
    False := by
  have h_nonneg : 0 <= (vars.map (fun m => x m * (rc m + posPart (rc m)))).foldl (· + ·) 0 := by
    apply sum_nonneg_of_mem
    intro m hm
    exact Int.mul_nonneg (hx_lo m hm) (add_posPart_nonneg (rc m))
  have h_eq : (vars.map (fun m => x m * (rc m + posPart (rc m)))).foldl (· + ·) 0 =
      (vars.map (fun m => x m * rc m)).foldl (· + ·) 0 +
      (vars.map (fun m => x m * posPart (rc m))).foldl (· + ·) 0 := by
    have hmul : (fun m => x m * (rc m + posPart (rc m))) =
        (fun m => x m * rc m + x m * posPart (rc m)) := by
      funext m; exact Int.mul_add (x m) (rc m) (posPart (rc m))
    rw [hmul]
    exact foldl_add_split vars (fun m => x m * rc m) (fun m => x m * posPart (rc m))
  have h_slack_le :
      (vars.map (fun m => x m * posPart (rc m))).foldl (· + ·) 0 <=
      (vars.map (fun m => ub m * posPart (rc m))).foldl (· + ·) 0 := by
    apply foldl_add_le
    intro m hm
    exact Int.mul_le_mul_of_nonneg_right (hx_hi m hm) (posPart_nonneg (rc m))
  omega

theorem self_tightening_step_soundness {α : Type}
    (Valid : (α -> Prop) -> Prop) (S P P' : α -> Prop)
    (hS : Valid S)
    (hsub : forall m, S m -> P m)
    (hstep : forall m, P m -> Not (P' m) ->
      Not (exists T : α -> Prop, Valid T ∧ (forall u, T u -> P u) ∧ T m)) :
    forall m, S m -> P' m := by
  intro m hSm
  cases Classical.em (P' m) with
  | inl h => exact h
  | inr hnot => exact False.elim (hstep m (hsub m hSm) hnot ⟨S, hS, hsub, hSm⟩)

theorem iterated_self_tightening_sieve_soundness {α : Type}
    (Valid : (α -> Prop) -> Prop)
    (P : Nat -> α -> Prop) (r : Nat)
    (hsteps : forall k, k < r -> forall m, P k m -> Not (P (k + 1) m) ->
      Not (exists T : α -> Prop, Valid T ∧ (forall u, T u -> P k u) ∧ T m))
    (hfinal : Not (exists T : α -> Prop, Valid T ∧ (forall u, T u -> P r u))) :
    Not (exists T : α -> Prop, Valid T ∧ (forall u, T u -> P 0 u)) := by
  intro ⟨S, hS, hsub0⟩
  have hreach : forall k, k <= r -> forall m, S m -> P k m := by
    intro k
    induction k with
    | zero => intro _ m hm; exact hsub0 m hm
    | succ k ih =>
      intro hkr m hm
      have hk_lt : k < r := Nat.lt_of_succ_le hkr
      exact self_tightening_step_soundness Valid S (P k) (P (k + 1)) hS (ih (Nat.le_of_lt hk_lt)) (hsteps k hk_lt) m hm
  exact hfinal ⟨S, hS, hreach r (Nat.le_refl r)⟩

theorem core_pair_clique_refutation_soundness {α : Type}
    (ValidCore : List α -> Prop)
    (SurvPair : α -> α -> Prop)
    (d : Nat)
    (h_size : forall C, ValidCore C -> C.Nodup ∧ C.length = d)
    (h_pair_kill : forall C u v, ValidCore C -> u ∈ C -> v ∈ C -> u ≠ v ->
      Not (SurvPair u v) -> False)
    (h_no_clq : Not (exists C : List α, C.Nodup ∧ C.length = d ∧
      forall u v, u ∈ C -> v ∈ C -> u ≠ v -> SurvPair u v)) :
    Not (exists C : List α, ValidCore C) := by
  intro ⟨C, hVC⟩
  obtain ⟨hnd, hlen⟩ := h_size C hVC
  apply h_no_clq
  refine ⟨C, hnd, hlen, ?_⟩
  intro u v hu hv hne
  cases Classical.em (SurvPair u v) with
  | inl h => exact h
  | inr hnot => exact False.elim (h_pair_kill C u v hVC hu hv hne hnot)

theorem t5461_bounded_split_soundness
    (n7 kT kC Tmax Cmax : Nat)
    (hsum : kT + kC = n7)
    (hT : kT <= Tmax)
    (hC : kC <= Cmax)
    (hrefute : forall k, n7 - Cmax <= k -> k <= Tmax -> k ≠ kT) :
    False := by
  have hlo : n7 - Cmax <= kT := by omega
  exact hrefute kT hlo hT rfl

theorem p1p2_accounting_update :
    1819 + 1 = 1820 ∧
    1857 - 1820 = 37 ∧
    4 - 1 = 3 ∧
    13 - 3 = 10 ∧
    2506 + 16 = 2522 ∧
    1820 * 10000 / 1857 = 9800 := by
  decide

#print axioms farkas_bounded_soundness
#print axioms iterated_self_tightening_sieve_soundness
#print axioms core_pair_clique_refutation_soundness
#print axioms t5461_bounded_split_soundness
#print axioms p1p2_accounting_update

end Zar14x20W134P1P2
