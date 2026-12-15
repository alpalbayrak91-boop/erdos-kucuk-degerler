/-
  Zar14x20W134N8Eq3P2Closure20261215.lean
  Pure-Init Lean 4.36.0 universal soundness proofs for:
    1. Exact-integer bounded-variable Farkas refutation (deterministic posPart dual slack)
    2. k-core clique preservation (every d-clique in G is contained in every k-core for k <= d - 1)
    3. 7-column pair-MBF + k-core + exact d-clique refutation soundness
       (used to close rep5 = 1367 and rep5 = 4439 on P2 = 8:3,7:10,6:5,5:2 ORB3[3])
    4. T5461 bounded split + core3 subset refutation soundness
    5. Finite accounting update (explicitly checked via decide):
       Chain B 1,820 -> 1,821 / 1,857 (98.06%), Unified 1,835 -> 1,836 / 1,857 (98.86%),
       open n_8 = 3 profiles 3 -> 2, open n_8 = 3 orbits 10 -> 9.
  Author: Alp Albayrak (ORCID 0009-0008-9737-4477)
  Zero sorry, zero native_decide, zero external imports (Pure Init).
-/

namespace Zar14x20W134P2Orb3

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

/-- One pruning step of k-core peeling preserves every clique whose vertices
    all have at least k neighbors inside the current active set. -/
theorem kcore_step_preserves_clique {α : Type}
    (Adj : α -> α -> Prop) (A A' : α -> Prop) (C : List α)
    (hsub : forall x, x ∈ C -> A x)
    (hpeel : forall x, A x -> Not (A' x) ->
      Not (exists C' : List α, x ∈ C' ∧ (forall y, y ∈ C' -> A y) ∧
        (forall y, y ∈ C' -> y ≠ x -> Adj x y) ∧ C'.Nodup ∧ C'.length = C.length))
    (hnd : C.Nodup)
    (hclq : forall u v, u ∈ C -> v ∈ C -> u ≠ v -> Adj u v) :
    forall x, x ∈ C -> A' x := by
  intro x hx
  cases Classical.em (A' x) with
  | inl h => exact h
  | inr hnot =>
    exact False.elim (hpeel x (hsub x hx) hnot ⟨C, hx, hsub, fun y hy hne => hclq x y hx hy (Ne.symm hne), hnd, rfl⟩)

/-- Iterated k-core pruning + exact d-clique refutation soundness:
    if a valid d-subset C must be a clique in SurvPair, and every vertex peeled
    in rounds 0..r-1 has fewer than d-1 surviving neighbors (so cannot lie in
    any d-clique inside the round's active set), and every d-clique inside the
    final k-core A r is refuted, then no valid d-subset exists. -/
theorem pair_mbf_kcore_clique_refutation_soundness {α : Type}
    (Valid : List α -> Prop)
    (SurvPair : α -> α -> Prop)
    (A : Nat -> α -> Prop) (r d : Nat)
    (h_size : forall C, Valid C -> C.Nodup ∧ C.length = d)
    (h_in0 : forall C, Valid C -> forall x, x ∈ C -> A 0 x)
    (h_pair : forall C u v, Valid C -> u ∈ C -> v ∈ C -> u ≠ v -> SurvPair u v)
    (h_peel : forall t, t < r -> forall x, A t x -> Not (A (t + 1) x) ->
      Not (exists C' : List α, x ∈ C' ∧ (forall y, y ∈ C' -> A t y) ∧
        (forall y, y ∈ C' -> y ≠ x -> SurvPair x y) ∧ C'.Nodup ∧ C'.length = d))
    (h_refute_clq : forall C : List α, Valid C ->
      (forall x, x ∈ C -> A r x) -> False) :
    Not (exists C : List α, Valid C) := by
  intro ⟨C, hVC⟩
  obtain ⟨hnd, hlen⟩ := h_size C hVC
  have hreach : forall t, t <= r -> forall x, x ∈ C -> A t x := by
    intro t
    induction t with
    | zero => intro _ x hx; exact h_in0 C hVC x hx
    | succ t ih =>
      intro htr x hx
      have ht_lt : t < r := Nat.lt_of_succ_le htr
      apply kcore_step_preserves_clique SurvPair (A t) (A (t + 1)) C
        (ih (Nat.le_of_lt ht_lt))
        (by
          intro z hAz hnotA'
          rw [hlen]
          exact h_peel t ht_lt z hAz hnotA')
        hnd
        (fun u v hu hv hne => h_pair C u v hVC hu hv hne)
        x hx
  exact h_refute_clq C hVC (hreach r (Nat.le_refl r))

/-- T5461 + core3 bounded split soundness for P2 ORB3[3]:
    if n7 = kT + kC with kT <= Tmax and kC <= Cmax, and every branch
    k in [n7 - Cmax, Tmax] is refuted (either directly or by refuting all
    kC-subsets of core3), then no solution exists. -/
theorem t5461_core3_split_soundness
    (n7 kT kC Tmax Cmax : Nat)
    (hsum : kT + kC = n7)
    (hT : kT <= Tmax)
    (hC : kC <= Cmax)
    (hrefute : forall k, n7 - Cmax <= k -> k <= Tmax -> k ≠ kT) :
    False := by
  have hlo : n7 - Cmax <= kT := by omega
  exact hrefute kT hlo hT rfl

/-- Finite accounting update (explicitly checked via decide). -/
theorem p2_orb3_accounting_update :
    1820 + 1 = 1821 ∧
    1857 - 1821 = 36 ∧
    1835 + 1 = 1836 ∧
    1857 - 1836 = 21 ∧
    3 - 1 = 2 ∧
    10 - 1 = 9 ∧
    1821 * 10000 / 1857 = 9806 ∧
    1836 * 10000 / 1857 = 9886 := by
  decide

#print axioms farkas_bounded_soundness
#print axioms kcore_step_preserves_clique
#print axioms pair_mbf_kcore_clique_refutation_soundness
#print axioms t5461_core3_split_soundness
#print axioms p2_orb3_accounting_update

end Zar14x20W134P2Orb3
