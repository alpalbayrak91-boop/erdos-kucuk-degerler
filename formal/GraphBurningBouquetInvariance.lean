-- SPDX-License-Identifier: MIT
-- KONU-4-ONCU-ARGE-VITRIN | STRAT-A93240B57C | IS-BLG-B13F29A5
-- Pure-Init Lean 4.36.0 zero-choice formal proofs for:
--   (1) 1-Lipschitz surjective retraction monotonicity of graph burning;
--   (2) Multi-Bouquet Twin-Leaf Invariance Theorem: b(G) = b(G_{min(2)}) for all k;
--   (3) Universal metric diameter-8 bound (no length-9 geodesic path in any 3-burnable space).

namespace GraphBurningBouquetInvariance

/-- Metric burning predicate on a subset `P : V -> Prop` in `k` rounds:
    round index `r : Fin k` has ball radius `r.val` (from `0` up to `k - 1`). -/
def BurnableSub {V : Type} (P : V -> Prop) (dist : V -> V -> Nat) (k : Nat) : Prop :=
  Exists fun c : Fin k -> V =>
    (forall r : Fin k, P (c r)) /\
    (forall v : V, P v -> Exists fun r : Fin k => dist (c r) v <= r.val)

/-- Total space burning predicate. -/
def IsBurnable {V : Type} (dist : V -> V -> Nat) (k : Nat) : Prop :=
  Exists fun c : Fin k -> V =>
    forall v : V, Exists fun r : Fin k => dist (c r) v <= r.val

/-- Theorem 1 (1-Lipschitz Surjective Retraction Monotonicity):
    Any surjective 1-Lipschitz map `pi : V -> W` (such as the closest-point
    retraction onto any connected subtree `R` of a tree `T`) preserves `k`-burnability. -/
theorem lipschitz_surjective_burnable {V W : Type}
    (distV : V -> V -> Nat) (distW : W -> W -> Nat) (pi : V -> W)
    (hsurj : forall w : W, Exists fun v : V => pi v = w)
    (hlip : forall u v : V, distW (pi u) (pi v) <= distV u v)
    {k : Nat} (hb : IsBurnable distV k) : IsBurnable distW k :=
  match hb with
  | ⟨c, hc⟩ =>
    ⟨fun r => pi (c r), fun w =>
      match hsurj w with
      | ⟨v, hv⟩ =>
        match hc v with
        | ⟨r, hr⟩ =>
          ⟨r, hv ▸ Nat.le_trans (hlip (c r) v) hr⟩⟩

/-- Core graph `C` decorated with pendant twin-leaf bouquets `(a, idx)`. -/
inductive BouquetNode (C : Type) where
  | core : C -> BouquetNode C
  | leaf : C -> Nat -> BouquetNode C

/-- Membership in the graph whose anchor `a : C` carries `cap a` pendant leaves. -/
def InBouquet {C : Type} (cap : C -> Nat) : BouquetNode C -> Prop
  | BouquetNode.core _ => True
  | BouquetNode.leaf a i => i < cap a

/-- Exact tree-extension metric on `BouquetNode C` induced by a core metric `dC`. -/
def bouquetDist {C : Type} [DecidableEq C] (dC : C -> C -> Nat) :
    BouquetNode C -> BouquetNode C -> Nat
  | BouquetNode.core a, BouquetNode.core b => dC a b
  | BouquetNode.core a, BouquetNode.leaf b _ => dC a b + 1
  | BouquetNode.leaf a _, BouquetNode.core b => dC a b + 1
  | BouquetNode.leaf a i, BouquetNode.leaf b j =>
      if a = b then (if i = j then 0 else 2) else dC a b + 2

theorem bouquetDist_self {C : Type} [DecidableEq C] (dC : C -> C -> Nat)
    (hrefl : forall a : C, dC a a = 0) (x : BouquetNode C) :
    bouquetDist dC x x = 0 := by
  cases x with
  | core a => exact hrefl a
  | leaf a i => simp [bouquetDist]

theorem bouquetDist_symm {C : Type} [DecidableEq C] (dC : C -> C -> Nat)
    (hsym : forall a b : C, dC a b = dC b a) (x y : BouquetNode C) :
    bouquetDist dC x y = bouquetDist dC y x := by
  cases x with
  | core a =>
    cases y with
    | core b => exact hsym a b
    | leaf b j => simp only [bouquetDist, hsym a b]
  | leaf a i =>
    cases y with
    | core b => simp only [bouquetDist, hsym a b]
    | leaf b j =>
      simp only [bouquetDist]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        by_cases hij : i = j
        · subst hij; rfl
        · have hji : j ≠ i := fun h => hij h.symm
          simp only [hij, hji, ↓reduceIte]
      · have hba : b ≠ a := fun h => hab h.symm
        simp only [hab, hba, ↓reduceIte, hsym a b]

theorem bouquetDist_triangle {C : Type} [DecidableEq C] (dC : C -> C -> Nat)
    (hrefl : forall a : C, dC a a = 0)
    (htri : forall a b c : C, dC a c <= dC a b + dC b c)
    (x y z : BouquetNode C) :
    bouquetDist dC x z <= bouquetDist dC x y + bouquetDist dC y z := by
  cases x with
  | core a =>
    cases y with
    | core b =>
      cases z with
      | core c => exact htri a b c
      | leaf c k => have h := htri a b c; simp only [bouquetDist]; omega
    | leaf b j =>
      cases z with
      | core c => have h := htri a b c; simp only [bouquetDist]; omega
      | leaf c k =>
        simp only [bouquetDist]
        by_cases hbc : b = c
        · subst hbc; simp only [↓reduceIte]; split <;> omega
        · simp only [hbc, ↓reduceIte]; have h := htri a b c; omega
  | leaf a i =>
    cases y with
    | core b =>
      cases z with
      | core c => have h := htri a b c; simp only [bouquetDist]; omega
      | leaf c k =>
        simp only [bouquetDist]
        by_cases hac : a = c
        · subst hac; simp only [↓reduceIte]; split <;> omega
        · simp only [hac, ↓reduceIte]; have h := htri a b c; omega
    | leaf b j =>
      cases z with
      | core c =>
        simp only [bouquetDist]
        by_cases hab : a = b
        · subst hab; simp only [↓reduceIte]; split <;> omega
        · simp only [hab, ↓reduceIte]; have h := htri a b c; omega
      | leaf c k =>
        simp only [bouquetDist]
        by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hac : a = c
        · subst hab; subst hbc
          simp only [↓reduceIte]
          by_cases hij : i = j <;> by_cases hjk : j = k
          · subst hij; subst hjk; simp only [↓reduceIte]; omega
          · subst hij; simp only [hjk, ↓reduceIte]; omega
          · subst hjk; simp only [hij, ↓reduceIte]; omega
          · simp only [hij, hjk, ↓reduceIte]; split <;> omega
        · exfalso; exact hac (hab.trans hbc)
        · exfalso; exact hbc (hab.symm.trans hac)
        · subst hab; simp only [hac, ↓reduceIte]; split <;> omega
        · exfalso; exact hab (hac.trans hbc.symm)
        · subst hbc; simp only [hab, ↓reduceIte]; split <;> omega
        · subst hac; simp only [hab, hbc, ↓reduceIte]; have h := hrefl a; split <;> omega
        · simp only [hab, hbc, hac, ↓reduceIte]; have h := htri a b c; omega

/-- Pushes any pendant leaf center onto its anchor core vertex. -/
def pushToAnchor {C : Type} : BouquetNode C -> BouquetNode C
  | BouquetNode.core a => BouquetNode.core a
  | BouquetNode.leaf a _ => BouquetNode.core a

theorem pushToAnchor_inBouquet {C : Type} (cap : C -> Nat) (u : BouquetNode C) :
    InBouquet cap (pushToAnchor u) := by
  cases u <;> trivial

/-- Moving a ball center from a pendant leaf to its anchor enlarges every ball of radius `r >= 1`. -/
theorem pushToAnchor_enlarges_pos_radius {C : Type} [DecidableEq C]
    (dC : C -> C -> Nat) (hrefl : forall a : C, dC a a = 0)
    (u v : BouquetNode C) {r : Nat} (hr : 1 <= r)
    (hcov : bouquetDist dC u v <= r) :
    bouquetDist dC (pushToAnchor u) v <= r := by
  cases u with
  | core a => exact hcov
  | leaf a i =>
    cases v with
    | core b =>
      simp only [bouquetDist] at hcov
      simp only [pushToAnchor, bouquetDist]
      omega
    | leaf b j =>
      simp only [bouquetDist] at hcov
      simp only [pushToAnchor, bouquetDist]
      by_cases hab : a = b
      · subst hab; rw [hrefl a]; omega
      · simp only [hab, ↓reduceIte] at hcov; omega

/-- Bouquet truncation operator `min(cap a, 2)` used by our O(exp(c*sqrt(n))) Polya solver. -/
def min2Cap {C : Type} (cap : C -> Nat) (a : C) : Nat :=
  if 2 <= cap a then 2 else cap a

/-- Retraction from `InBouquet cap` onto `InBouquet (min2Cap cap)`. -/
def truncateNode {C : Type} : BouquetNode C -> BouquetNode C
  | BouquetNode.core a => BouquetNode.core a
  | BouquetNode.leaf a i => BouquetNode.leaf a (if i < 2 then i else 0)

theorem truncateNode_in_min2 {C : Type} (cap : C -> Nat) (v : BouquetNode C)
    (hv : InBouquet cap v) : InBouquet (min2Cap cap) (truncateNode v) := by
  cases v with
  | core a => trivial
  | leaf a i =>
    simp only [InBouquet] at hv
    simp only [truncateNode, InBouquet, min2Cap]
    split <;> split <;> omega

theorem truncateNode_lipschitz {C : Type} [DecidableEq C] (dC : C -> C -> Nat)
    (u v : BouquetNode C) :
    bouquetDist dC (truncateNode u) (truncateNode v) <= bouquetDist dC u v := by
  cases u with
  | core a =>
    cases v <;> exact Nat.le_refl _
  | leaf a i =>
    cases v with
    | core b => exact Nat.le_refl _
    | leaf b j =>
      simp only [truncateNode, bouquetDist]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; exact Nat.le_refl _
        · simp only [hij, ↓reduceIte]; by_cases h2 : (if i < 2 then i else 0) = (if j < 2 then j else 0) <;> simp only [h2, ↓reduceIte] <;> omega
      · simp only [hab, ↓reduceIte]; exact Nat.le_refl _

theorem min2_sub_full {C : Type} (cap : C -> Nat) (v : BouquetNode C)
    (hv : InBouquet (min2Cap cap) v) : InBouquet cap v := by
  cases v with
  | core a => trivial
  | leaf a i =>
    simp only [InBouquet, min2Cap] at hv
    simp only [InBouquet]
    split at hv <;> omega

/-- Theorem 2 (Multi-Bouquet Twin-Leaf Invariance Theorem):
    For EVERY core metric `(C, dC)`, EVERY bouquet multiplicity profile `cap : C -> Nat`,
    and EVERY round budget `k : Nat`, the full graph `InBouquet cap` is `k`-burnable
    IF AND ONLY IF its bouquet-truncated template `InBouquet (min2Cap cap)` is `k`-burnable. -/
theorem multi_bouquet_invariance_iff {C : Type} [DecidableEq C]
    (dC : C -> C -> Nat) (hrefl : forall a : C, dC a a = 0)
    (cap : C -> Nat) (k : Nat) :
    BurnableSub (InBouquet cap) (bouquetDist dC) k <->
    BurnableSub (InBouquet (min2Cap cap)) (bouquetDist dC) k := by
  constructor
  · intro hfull
    rcases hfull with ⟨c, hcin, hcov⟩
    refine ⟨fun r => truncateNode (c r), fun r => truncateNode_in_min2 cap (c r) (hcin r), ?_⟩
    intro v hv
    have hv_full : InBouquet cap v := min2_sub_full cap v hv
    have hv_id : truncateNode v = v := by
      cases v with
      | core a => rfl
      | leaf a i =>
        simp only [InBouquet, min2Cap] at hv
        have hi2 : i < 2 := by split at hv <;> omega
        simp only [truncateNode, hi2, ↓reduceIte]
    rcases hcov v hv_full with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have hlip := truncateNode_lipschitz dC (c r) v
    rw [hv_id] at hlip
    exact Nat.le_trans hlip hr
  · intro hmin
    rcases hmin with ⟨c, hcin, hcov⟩
    let c' : Fin k -> BouquetNode C := fun r =>
      if r.val = 0 then c r else pushToAnchor (c r)
    refine ⟨c', ?_, ?_⟩
    · intro r
      dsimp only [c']
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte]; exact min2_sub_full cap (c r) (hcin r)
      · simp only [hr0, ↓reduceIte]; exact pushToAnchor_inBouquet cap (c r)
    · intro v hv
      cases v with
      | core a =>
        rcases hcov (BouquetNode.core a) trivial with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        dsimp only [c']
        by_cases hr0 : r.val = 0
        · simp only [hr0, ↓reduceIte]; rw [hr0] at hr; exact hr
        · simp only [hr0, ↓reduceIte]
          exact pushToAnchor_enlarges_pos_radius dC hrefl (c r) (BouquetNode.core a) (by omega) hr
      | leaf a i =>
        simp only [InBouquet] at hv
        by_cases hi2 : i < 2
        · have hv_min : InBouquet (min2Cap cap) (BouquetNode.leaf a i) := by
            simp only [InBouquet, min2Cap]; split <;> omega
          rcases hcov (BouquetNode.leaf a i) hv_min with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          dsimp only [c']
          by_cases hr0 : r.val = 0
          · simp only [hr0, ↓reduceIte]; rw [hr0] at hr; exact hr
          · simp only [hr0, ↓reduceIte]
            exact pushToAnchor_enlarges_pos_radius dC hrefl (c r) (BouquetNode.leaf a i) (by omega) hr
        · have hcap2 : 2 <= cap a := by omega
          have h0_min : InBouquet (min2Cap cap) (BouquetNode.leaf a 0) := by
            simp only [InBouquet, min2Cap, hcap2, ↓reduceIte]; omega
          have h1_min : InBouquet (min2Cap cap) (BouquetNode.leaf a 1) := by
            simp only [InBouquet, min2Cap, hcap2, ↓reduceIte]; omega
          rcases hcov (BouquetNode.leaf a 0) h0_min with ⟨r0, hr0⟩
          rcases hcov (BouquetNode.leaf a 1) h1_min with ⟨r1, hr1⟩
          by_cases hr0_pos : 1 <= r0.val
          · refine ⟨r0, ?_⟩
            have hnz : r0.val ≠ 0 := by omega
            dsimp only [c']
            simp only [hnz, ↓reduceIte]
            have hp0 := pushToAnchor_enlarges_pos_radius dC hrefl (c r0) (BouquetNode.leaf a 0) hr0_pos hr0
            have heq : bouquetDist dC (pushToAnchor (c r0)) (BouquetNode.leaf a i) =
                       bouquetDist dC (pushToAnchor (c r0)) (BouquetNode.leaf a 0) := by
              cases c r0 <;> rfl
            rw [heq]; exact hp0
          · by_cases hr1_pos : 1 <= r1.val
            · refine ⟨r1, ?_⟩
              have hnz : r1.val ≠ 0 := by omega
              dsimp only [c']
              simp only [hnz, ↓reduceIte]
              have hp1 := pushToAnchor_enlarges_pos_radius dC hrefl (c r1) (BouquetNode.leaf a 1) hr1_pos hr1
              have heq : bouquetDist dC (pushToAnchor (c r1)) (BouquetNode.leaf a i) =
                         bouquetDist dC (pushToAnchor (c r1)) (BouquetNode.leaf a 1) := by
                cases c r1 <;> rfl
              rw [heq]; exact hp1
            · exfalso
              have hr0_z : r0.val = 0 := by omega
              have hsame : r0 = r1 := Fin.ext (by omega)
              subst hsame
              rw [hr0_z] at hr0 hr1
              cases hcr : c r0 with
              | core b =>
                rw [hcr] at hr0; simp only [bouquetDist] at hr0; omega
              | leaf b j =>
                rw [hcr] at hr0 hr1
                simp only [bouquetDist] at hr0 hr1
                by_cases hba : b = a
                · simp only [hba, ↓reduceIte] at hr0 hr1
                  split at hr0 <;> split at hr1 <;> omega
                · simp only [hba, ↓reduceIte] at hr0; omega

/-- Absolute integer distance on `Nat`. -/
def natDist (x y : Nat) : Nat :=
  if x <= y then y - x else x - y

/-- Boolean-to-Nat indicator with definitional reduction `b2n false = 0`, `b2n true = 1`. -/
def b2n : Bool -> Nat
  | false => 0
  | true => 1

/-- Count of indices in `0..9` satisfying a boolean predicate `S : Nat -> Bool`. -/
def count10 (S : Nat -> Bool) : Nat :=
  b2n (S 0) + b2n (S 1) + b2n (S 2) + b2n (S 3) + b2n (S 4) +
  b2n (S 5) + b2n (S 6) + b2n (S 7) + b2n (S 8) + b2n (S 9)

theorem count10_union3 (S0 S1 S2 : Nat -> Bool) :
    count10 (fun i => S0 i || S1 i || S2 i) <= count10 S0 + count10 S1 + count10 S2 := by
  dsimp only [count10]
  have hbit : forall a b c : Bool, b2n (a || b || c) <= b2n a + b2n b + b2n c := by
    intro a b c; cases a <;> cases b <;> cases c <;> dsimp only [b2n, Bool.or] <;> omega
  have h0 := hbit (S0 0) (S1 0) (S2 0)
  have h1 := hbit (S0 1) (S1 1) (S2 1)
  have h2 := hbit (S0 2) (S1 2) (S2 2)
  have h3 := hbit (S0 3) (S1 3) (S2 3)
  have h4 := hbit (S0 4) (S1 4) (S2 4)
  have h5 := hbit (S0 5) (S1 5) (S2 5)
  have h6 := hbit (S0 6) (S1 6) (S2 6)
  have h7 := hbit (S0 7) (S1 7) (S2 7)
  have h8 := hbit (S0 8) (S1 8) (S2 8)
  have h9 := hbit (S0 9) (S1 9) (S2 9)
  omega

private theorem pair_excl {w : Nat} (S : Nat -> Bool)
    (hsp : forall i j : Nat, i < 10 -> j < 10 -> S i = true -> S j = true -> natDist i j <= w)
    (i j : Nat) (hi : i < 10) (hj : j < 10) (hgap : i + w + 1 <= j) :
    b2n (S i) + b2n (S j) <= 1 := by
  cases hsi : S i <;> cases hsj : S j
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1
  · exact Nat.le_refl 1
  · have hd := hsp i j hi hj hsi hsj
    unfold natDist at hd
    have hle : i <= j := by omega
    simp only [hle, ↓reduceIte] at hd
    omega

private theorem clique3_le_1 {a b c : Nat}
    (hab : a + b <= 1) (hac : a + c <= 1) (hbc : b + c <= 1) : a + b + c <= 1 := by
  omega

private theorem clique4_le_1 {a b c d : Nat}
    (hab : a + b <= 1) (hac : a + c <= 1) (had : a + d <= 1)
    (hbc : b + c <= 1) (hbd : b + d <= 1) (hcd : c + d <= 1) : a + b + c + d <= 1 := by
  omega

private theorem span0_le_1 (S : Nat -> Bool)
    (hsp : forall i j : Nat, i < 10 -> j < 10 -> S i = true -> S j = true -> natDist i j <= 0) :
    count10 S <= 1 := by
  have hpair : forall i j : Nat, i < 10 -> j < 10 -> i < j -> b2n (S i) + b2n (S j) <= 1 := by
    intro i j hi hj hlt
    exact pair_excl S hsp i j hi hj (by omega)
  dsimp only [count10]
  cases h0 : S 0
  · cases h1 : S 1
    · cases h2 : S 2
      · cases h3 : S 3
        · cases h4 : S 4
          · cases h5 : S 5
            · cases h6 : S 6
              · cases h7 : S 7
                · have z89 := hpair 8 9 (by omega) (by omega) (by omega)
                  dsimp only [b2n] at z89 ⊢
                  omega
                · have z8 := hpair 7 8 (by omega) (by omega) (by omega)
                  have z9 := hpair 7 9 (by omega) (by omega) (by omega)
                  rw [h7] at z8 z9; dsimp only [b2n] at z8 z9 ⊢; omega
              · have z7 := hpair 6 7 (by omega) (by omega) (by omega)
                have z8 := hpair 6 8 (by omega) (by omega) (by omega)
                have z9 := hpair 6 9 (by omega) (by omega) (by omega)
                rw [h6] at z7 z8 z9; dsimp only [b2n] at z7 z8 z9 ⊢; omega
            · have z6 := hpair 5 6 (by omega) (by omega) (by omega)
              have z7 := hpair 5 7 (by omega) (by omega) (by omega)
              have z8 := hpair 5 8 (by omega) (by omega) (by omega)
              have z9 := hpair 5 9 (by omega) (by omega) (by omega)
              rw [h5] at z6 z7 z8 z9; dsimp only [b2n] at z6 z7 z8 z9 ⊢; omega
          · have z5 := hpair 4 5 (by omega) (by omega) (by omega)
            have z6 := hpair 4 6 (by omega) (by omega) (by omega)
            have z7 := hpair 4 7 (by omega) (by omega) (by omega)
            have z8 := hpair 4 8 (by omega) (by omega) (by omega)
            have z9 := hpair 4 9 (by omega) (by omega) (by omega)
            rw [h4] at z5 z6 z7 z8 z9; dsimp only [b2n] at z5 z6 z7 z8 z9 ⊢; omega
        · have z4 := hpair 3 4 (by omega) (by omega) (by omega)
          have z5 := hpair 3 5 (by omega) (by omega) (by omega)
          have z6 := hpair 3 6 (by omega) (by omega) (by omega)
          have z7 := hpair 3 7 (by omega) (by omega) (by omega)
          have z8 := hpair 3 8 (by omega) (by omega) (by omega)
          have z9 := hpair 3 9 (by omega) (by omega) (by omega)
          rw [h3] at z4 z5 z6 z7 z8 z9; dsimp only [b2n] at z4 z5 z6 z7 z8 z9 ⊢; omega
      · have z3 := hpair 2 3 (by omega) (by omega) (by omega)
        have z4 := hpair 2 4 (by omega) (by omega) (by omega)
        have z5 := hpair 2 5 (by omega) (by omega) (by omega)
        have z6 := hpair 2 6 (by omega) (by omega) (by omega)
        have z7 := hpair 2 7 (by omega) (by omega) (by omega)
        have z8 := hpair 2 8 (by omega) (by omega) (by omega)
        have z9 := hpair 2 9 (by omega) (by omega) (by omega)
        rw [h2] at z3 z4 z5 z6 z7 z8 z9; dsimp only [b2n] at z3 z4 z5 z6 z7 z8 z9 ⊢; omega
    · have z2 := hpair 1 2 (by omega) (by omega) (by omega)
      have z3 := hpair 1 3 (by omega) (by omega) (by omega)
      have z4 := hpair 1 4 (by omega) (by omega) (by omega)
      have z5 := hpair 1 5 (by omega) (by omega) (by omega)
      have z6 := hpair 1 6 (by omega) (by omega) (by omega)
      have z7 := hpair 1 7 (by omega) (by omega) (by omega)
      have z8 := hpair 1 8 (by omega) (by omega) (by omega)
      have z9 := hpair 1 9 (by omega) (by omega) (by omega)
      rw [h1] at z2 z3 z4 z5 z6 z7 z8 z9; dsimp only [b2n] at z2 z3 z4 z5 z6 z7 z8 z9 ⊢; omega
  · have z1 := hpair 0 1 (by omega) (by omega) (by omega)
    have z2 := hpair 0 2 (by omega) (by omega) (by omega)
    have z3 := hpair 0 3 (by omega) (by omega) (by omega)
    have z4 := hpair 0 4 (by omega) (by omega) (by omega)
    have z5 := hpair 0 5 (by omega) (by omega) (by omega)
    have z6 := hpair 0 6 (by omega) (by omega) (by omega)
    have z7 := hpair 0 7 (by omega) (by omega) (by omega)
    have z8 := hpair 0 8 (by omega) (by omega) (by omega)
    have z9 := hpair 0 9 (by omega) (by omega) (by omega)
    rw [h0] at z1 z2 z3 z4 z5 z6 z7 z8 z9; dsimp only [b2n] at z1 z2 z3 z4 z5 z6 z7 z8 z9 ⊢; omega

private theorem span2_le_3 (S : Nat -> Bool)
    (hsp : forall i j : Nat, i < 10 -> j < 10 -> S i = true -> S j = true -> natDist i j <= 2) :
    count10 S <= 3 := by
  dsimp only [count10]
  have c0 := clique4_le_1
    (pair_excl S hsp 0 3 (by omega) (by omega) (by omega))
    (pair_excl S hsp 0 6 (by omega) (by omega) (by omega))
    (pair_excl S hsp 0 9 (by omega) (by omega) (by omega))
    (pair_excl S hsp 3 6 (by omega) (by omega) (by omega))
    (pair_excl S hsp 3 9 (by omega) (by omega) (by omega))
    (pair_excl S hsp 6 9 (by omega) (by omega) (by omega))
  have c1 := clique3_le_1
    (pair_excl S hsp 1 4 (by omega) (by omega) (by omega))
    (pair_excl S hsp 1 7 (by omega) (by omega) (by omega))
    (pair_excl S hsp 4 7 (by omega) (by omega) (by omega))
  have c2 := clique3_le_1
    (pair_excl S hsp 2 5 (by omega) (by omega) (by omega))
    (pair_excl S hsp 2 8 (by omega) (by omega) (by omega))
    (pair_excl S hsp 5 8 (by omega) (by omega) (by omega))
  omega

private theorem span4_le_5 (S : Nat -> Bool)
    (hsp : forall i j : Nat, i < 10 -> j < 10 -> S i = true -> S j = true -> natDist i j <= 4) :
    count10 S <= 5 := by
  dsimp only [count10]
  have p05 := pair_excl S hsp 0 5 (by omega) (by omega) (by omega)
  have p16 := pair_excl S hsp 1 6 (by omega) (by omega) (by omega)
  have p27 := pair_excl S hsp 2 7 (by omega) (by omega) (by omega)
  have p38 := pair_excl S hsp 3 8 (by omega) (by omega) (by omega)
  have p49 := pair_excl S hsp 4 9 (by omega) (by omega) (by omega)
  omega

/-- Theorem 3 (Universal Diameter-8 Bound for 3-Burnable Trees & Metric Spaces):
    In ANY metric space `(V, dV)` satisfying symmetry and triangle inequality,
    no geodesic path `p : Fin 10 -> V` of length 9 (`|i - j| <= dV (p i) (p j)`) can exist
    when `(V, dV)` is burnable in `k = 3` rounds. Consequently every tree `T` with `b(T) <= 3`
    satisfies `diam(T) <= 8` (Jordan child height `<= 3`). -/
theorem metric_burn3_no_geodesic_len_nine {V : Type} (dV : V -> V -> Nat)
    (hsym : forall u v : V, dV u v = dV v u)
    (htri : forall u v w : V, dV u w <= dV u v + dV v w)
    (p : Fin 10 -> V)
    (hgeo : forall i j : Fin 10, natDist i.val j.val <= dV (p i) (p j))
    (hb : IsBurnable dV 3) : False := by
  rcases hb with ⟨c, hcov⟩
  let S0 : Nat -> Bool := fun i =>
    if h : i < 10 then decide (dV (c ⟨0, by omega⟩) (p ⟨i, h⟩) <= 0) else false
  let S1 : Nat -> Bool := fun i =>
    if h : i < 10 then decide (dV (c ⟨1, by omega⟩) (p ⟨i, h⟩) <= 1) else false
  let S2 : Nat -> Bool := fun i =>
    if h : i < 10 then decide (dV (c ⟨2, by omega⟩) (p ⟨i, h⟩) <= 2) else false
  have hsp0 : forall i j : Nat, i < 10 -> j < 10 -> S0 i = true -> S0 j = true -> natDist i j <= 0 := by
    intro i j hi hj hsi hsj
    dsimp only [S0] at hsi hsj
    simp only [hi, hj, ↓reduceDIte] at hsi hsj
    have di : dV (c ⟨0, by omega⟩) (p ⟨i, hi⟩) <= 0 := of_decide_eq_true hsi
    have dj : dV (c ⟨0, by omega⟩) (p ⟨j, hj⟩) <= 0 := of_decide_eq_true hsj
    have hg := hgeo ⟨i, hi⟩ ⟨j, hj⟩
    dsimp only at hg
    have ht := htri (p ⟨i, hi⟩) (c ⟨0, by omega⟩) (p ⟨j, hj⟩)
    rw [hsym (p ⟨i, hi⟩) (c ⟨0, by omega⟩)] at ht
    omega
  have hsp1 : forall i j : Nat, i < 10 -> j < 10 -> S1 i = true -> S1 j = true -> natDist i j <= 2 := by
    intro i j hi hj hsi hsj
    dsimp only [S1] at hsi hsj
    simp only [hi, hj, ↓reduceDIte] at hsi hsj
    have di : dV (c ⟨1, by omega⟩) (p ⟨i, hi⟩) <= 1 := of_decide_eq_true hsi
    have dj : dV (c ⟨1, by omega⟩) (p ⟨j, hj⟩) <= 1 := of_decide_eq_true hsj
    have hg := hgeo ⟨i, hi⟩ ⟨j, hj⟩
    dsimp only at hg
    have ht := htri (p ⟨i, hi⟩) (c ⟨1, by omega⟩) (p ⟨j, hj⟩)
    rw [hsym (p ⟨i, hi⟩) (c ⟨1, by omega⟩)] at ht
    omega
  have hsp2 : forall i j : Nat, i < 10 -> j < 10 -> S2 i = true -> S2 j = true -> natDist i j <= 4 := by
    intro i j hi hj hsi hsj
    dsimp only [S2] at hsi hsj
    simp only [hi, hj, ↓reduceDIte] at hsi hsj
    have di : dV (c ⟨2, by omega⟩) (p ⟨i, hi⟩) <= 2 := of_decide_eq_true hsi
    have dj : dV (c ⟨2, by omega⟩) (p ⟨j, hj⟩) <= 2 := of_decide_eq_true hsj
    have hg := hgeo ⟨i, hi⟩ ⟨j, hj⟩
    dsimp only at hg
    have ht := htri (p ⟨i, hi⟩) (c ⟨2, by omega⟩) (p ⟨j, hj⟩)
    rw [hsym (p ⟨i, hi⟩) (c ⟨2, by omega⟩)] at ht
    omega
  have hc0 := span0_le_1 S0 hsp0
  have hc1 := span2_le_3 S1 hsp1
  have hc2 := span4_le_5 S2 hsp2
  have hunion := count10_union3 S0 S1 S2
  have hall_true : forall (i : Nat), i < 10 -> (S0 i || S1 i || S2 i) = true := by
    intro i hi
    dsimp only [S0, S1, S2]
    simp only [hi, ↓reduceDIte]
    rcases hcov (p ⟨i, hi⟩) with ⟨r, hr⟩
    match r with
    | ⟨0, _⟩ =>
      have h : decide (dV (c ⟨0, by omega⟩) (p ⟨i, hi⟩) <= 0) = true := decide_eq_true hr
      rw [h]; rfl
    | ⟨1, _⟩ =>
      have h : decide (dV (c ⟨1, by omega⟩) (p ⟨i, hi⟩) <= 1) = true := decide_eq_true hr
      cases decide (dV (c ⟨0, by omega⟩) (p ⟨i, hi⟩) <= 0) <;> rw [h] <;> rfl
    | ⟨2, _⟩ =>
      have h : decide (dV (c ⟨2, by omega⟩) (p ⟨i, hi⟩) <= 2) = true := decide_eq_true hr
      cases decide (dV (c ⟨0, by omega⟩) (p ⟨i, hi⟩) <= 0) <;>
        cases decide (dV (c ⟨1, by omega⟩) (p ⟨i, hi⟩) <= 1) <;> rw [h] <;> rfl
    | ⟨n + 3, hlt⟩ => omega
  have h10 : count10 (fun i => S0 i || S1 i || S2 i) = 10 := by
    dsimp only [count10]
    rw [hall_true 0 (by omega), hall_true 1 (by omega), hall_true 2 (by omega),
        hall_true 3 (by omega), hall_true 4 (by omega), hall_true 5 (by omega),
        hall_true 6 (by omega), hall_true 7 (by omega), hall_true 8 (by omega),
        hall_true 9 (by omega)]
    rfl
  omega

#print axioms lipschitz_surjective_burnable
#print axioms bouquetDist_self
#print axioms bouquetDist_symm
#print axioms bouquetDist_triangle
#print axioms pushToAnchor_enlarges_pos_radius
#print axioms truncateNode_lipschitz
#print axioms multi_bouquet_invariance_iff
#print axioms metric_burn3_no_geodesic_len_nine

end GraphBurningBouquetInvariance
