set_option warningAsError true

namespace Erdos585TwoCycleBridge

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

def finListFrom (m : Nat) : (k : Nat) → k ≤ m → List (Fin m)
  | 0, _ => []
  | k + 1, h => finListFrom m k (Nat.le_of_succ_le h) ++ [⟨k, h⟩]

theorem finListFrom_succ (m k : Nat) (h : k + 1 ≤ m) :
    finListFrom m (k + 1) h = finListFrom m k (Nat.le_of_succ_le h) ++ [⟨k, h⟩] := rfl

def finList (n : Nat) : List (Fin n) :=
  finListFrom n n (Nat.le_refl n)

def degOn {n : Nat} (E : Fin n → Fin n → Bool) (S : Fin n → Bool) (u : Fin n) : Nat :=
  (finList n).countP (fun v => S v && E u v)

def Has4RegSubgraph {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ (S : Fin n → Bool) (H : SimpleGraph n),
    (∃ u, S u = true) ∧
    (∀ u v, H.adj u v = true → G.adj u v = true) ∧
    (∀ u, S u = true → degOn H.adj S u = 4)

def HasTwoEdgeDisjoint2RegOnSameVertices {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ (S : Fin n → Bool) (H1 H2 : SimpleGraph n),
    (∃ u, S u = true) ∧
    (∀ u v, H1.adj u v = true → G.adj u v = true) ∧
    (∀ u v, H2.adj u v = true → G.adj u v = true) ∧
    (∀ u v, !(H1.adj u v && H2.adj u v) = true) ∧
    (∀ u, S u = true → degOn H1.adj S u = 2) ∧
    (∀ u, S u = true → degOn H2.adj S u = 2)

theorem countP_or_disjoint {α : Type} (l : List α) (p q : α → Bool)
    (hdisj : ∀ x, !(p x && q x) = true) :
    l.countP (fun x => p x || q x) = l.countP p + l.countP q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons]
    have h := hdisj a
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

theorem unionOfTwoDisjoint2RegIs4Reg {n : Nat} (G : SimpleGraph n)
    (h : HasTwoEdgeDisjoint2RegOnSameVertices G) : Has4RegSubgraph G := by
  rcases h with ⟨S, H1, H2, hne, hsub1, hsub2, hdisj, hdeg1, hdeg2⟩
  let H : SimpleGraph n := {
    adj := fun u v => H1.adj u v || H2.adj u v
    symm := fun u v => by rw [H1.symm u v, H2.symm u v]
    loopless := fun u => by rw [H1.loopless u, H2.loopless u]; rfl
  }
  refine ⟨S, H, hne, ?_, ?_⟩
  · intro u v huv
    cases h1 : H1.adj u v
    · simp [H, h1] at huv; exact hsub2 u v huv
    · exact hsub1 u v h1
  · intro u hu
    have hstep : degOn H.adj S u =
        (finList n).countP (fun v => (S v && H1.adj u v) || (S v && H2.adj u v)) := by
      unfold degOn
      congr 1
      funext v
      dsimp [H]
      cases S v <;> cases H1.adj u v <;> cases H2.adj u v <;> rfl
    rw [hstep, countP_or_disjoint]
    · have d1 := hdeg1 u hu
      have d2 := hdeg2 u hu
      unfold degOn at d1 d2
      omega
    · intro v
      have hd := hdisj u v
      cases hS : S v <;> cases h1 : H1.adj u v <;> cases h2 : H2.adj u v <;> simp_all

theorem no4reg_implies_no_two_disjoint_2reg {n : Nat} (G : SimpleGraph n)
    (hno4 : ¬ Has4RegSubgraph G) : ¬ HasTwoEdgeDisjoint2RegOnSameVertices G := by
  intro h2
  exact hno4 (unionOfTwoDisjoint2RegIs4Reg G h2)

def succAbove {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < p.val then
    ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩
  else
    ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

def deleteVertex {n : Nat} (G : SimpleGraph (n + 1)) (p : Fin (n + 1)) : SimpleGraph n where
  adj i j := G.adj (succAbove p i) (succAbove p j)
  symm i j := G.symm (succAbove p i) (succAbove p j)
  loopless i := G.loopless (succAbove p i)

def liftSet {n : Nat} (p : Fin (n + 1)) (S : Fin n → Bool) (x : Fin (n + 1)) : Bool :=
  if _h1 : x.val < p.val then
    S ⟨x.val, by omega⟩
  else if _h2 : x.val = p.val then
    false
  else
    S ⟨x.val - 1, by omega⟩

def liftGraph {n : Nat} (p : Fin (n + 1)) (H : SimpleGraph n) : SimpleGraph (n + 1) where
  adj x y :=
    if _hx1 : x.val < p.val then
      if _hy1 : y.val < p.val then H.adj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩
      else if _hy2 : y.val = p.val then false
      else H.adj ⟨x.val, by omega⟩ ⟨y.val - 1, by omega⟩
    else if _hx2 : x.val = p.val then false
    else
      if _hy1 : y.val < p.val then H.adj ⟨x.val - 1, by omega⟩ ⟨y.val, by omega⟩
      else if _hy2 : y.val = p.val then false
      else H.adj ⟨x.val - 1, by omega⟩ ⟨y.val - 1, by omega⟩
  symm x y := by
    by_cases hx1 : x.val < p.val <;> by_cases hx2 : x.val = p.val <;>
    by_cases hy1 : y.val < p.val <;> by_cases hy2 : y.val = p.val <;>
    simp [hx1, hx2, hy1, hy2] <;> exact H.symm _ _
  loopless x := by
    by_cases hx1 : x.val < p.val <;> by_cases hx2 : x.val = p.val <;>
    simp [hx1, hx2, H.loopless]

theorem liftSet_succAbove {n : Nat} (p : Fin (n + 1)) (S : Fin n → Bool) (i : Fin n) :
    liftSet p S (succAbove p i) = S i := by
  unfold liftSet succAbove
  split
  · simp
  · rename_i h
    have h1 : ¬ (i.val + 1 < p.val) := by omega
    have h2 : ¬ (i.val + 1 = p.val) := by omega
    simp [h1, h2]

theorem liftSet_self {n : Nat} (p : Fin (n + 1)) (S : Fin n → Bool) :
    liftSet p S p = false := by
  unfold liftSet
  have h1 : ¬ (p.val < p.val) := Nat.lt_irrefl p.val
  simp [h1]

theorem liftGraph_succAbove {n : Nat} (p : Fin (n + 1)) (H : SimpleGraph n) (i j : Fin n) :
    (liftGraph p H).adj (succAbove p i) (succAbove p j) = H.adj i j := by
  unfold liftGraph succAbove
  split <;> split
  · rename_i hi hj; simp [hi, hj]
  · rename_i hi hj
    have hj1 : ¬ (j.val + 1 < p.val) := by omega
    have hj2 : ¬ (j.val + 1 = p.val) := by omega
    simp [hi, hj1, hj2]
  · rename_i hi hj
    have hi1 : ¬ (i.val + 1 < p.val) := by omega
    have hi2 : ¬ (i.val + 1 = p.val) := by omega
    simp [hi1, hi2, hj]
  · rename_i hi hj
    have hi1 : ¬ (i.val + 1 < p.val) := by omega
    have hi2 : ¬ (i.val + 1 = p.val) := by omega
    have hj1 : ¬ (j.val + 1 < p.val) := by omega
    have hj2 : ¬ (j.val + 1 = p.val) := by omega
    simp [hi1, hi2, hj1, hj2]

theorem countP_append {α : Type} (l1 l2 : List α) (f : α → Bool) :
    (l1 ++ l2).countP f = l1.countP f + l2.countP f := by
  induction l1 with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, List.countP_cons, ih]
    cases f a <;> simp <;> omega

theorem countP_finListFrom_le {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → Bool)
    (k : Nat) (hk : k ≤ n) (hkp : k ≤ p.val) :
    (finListFrom (n + 1) k (Nat.le_trans hk (Nat.le_succ n))).countP f =
    (finListFrom n k hk).countP (fun i => f (succAbove p i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [finListFrom_succ, finListFrom_succ]
    simp only [countP_append, List.countP_cons, List.countP_nil]
    have hlt : k < p.val := by omega
    have hsa : succAbove p ⟨k, hk⟩ = ⟨k, Nat.le_trans hk (Nat.le_succ n)⟩ := by
      unfold succAbove; simp [hlt]
    rw [ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hkp), hsa]

theorem countP_finListFrom_ge {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → Bool)
    (hfp : f p = false) (k : Nat) (hk : k ≤ n) (hkp : p.val ≤ k) :
    (finListFrom (n + 1) (k + 1) (Nat.succ_le_succ hk)).countP f =
    (finListFrom n k hk).countP (fun i => f (succAbove p i)) := by
  induction k with
  | zero =>
    have hp0 : p.val = 0 := by omega
    have hpeq : (⟨0, Nat.succ_le_succ hk⟩ : Fin (n + 1)) = p := Fin.ext hp0.symm
    simp only [finListFrom, countP_append, List.countP_cons, List.countP_nil, hpeq, hfp]
    rfl
  | succ k ih =>
    by_cases hcase : p.val ≤ k
    · rw [finListFrom_succ (n + 1) (k + 1), finListFrom_succ n k]
      simp only [countP_append, List.countP_cons, List.countP_nil]
      have hge : ¬ (k < p.val) := by omega
      have hsa : succAbove p ⟨k, hk⟩ = ⟨k + 1, Nat.succ_le_succ hk⟩ := by
        unfold succAbove; simp [hge]
      rw [ih (Nat.le_of_succ_le hk) hcase, hsa]
    · have hpeq_val : p.val = k + 1 := by omega
      have hpeq : (⟨k + 1, Nat.succ_le_succ hk⟩ : Fin (n + 1)) = p := Fin.ext hpeq_val.symm
      have hle : k + 1 ≤ p.val := by omega
      rw [finListFrom_succ (n + 1) (k + 1)]
      simp only [countP_append, List.countP_cons, List.countP_nil, hpeq, hfp]
      have h1 := countP_finListFrom_le p f (k + 1) hk hle
      rw [h1]
      simp

theorem countP_finList_succAbove {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → Bool)
    (hfp : f p = false) :
    (finList (n + 1)).countP f = (finList n).countP (fun i => f (succAbove p i)) := by
  unfold finList
  by_cases hpn : p.val ≤ n
  · exact countP_finListFrom_ge p f hfp n (Nat.le_refl n) hpn
  · omega

theorem deleteAnyVertex_preserves_no4reg {n : Nat} (G : SimpleGraph (n + 1)) (p : Fin (n + 1))
    (hno4 : ¬ Has4RegSubgraph G) : ¬ Has4RegSubgraph (deleteVertex G p) := by
  intro h4
  apply hno4
  rcases h4 with ⟨S, H, ⟨u0, hu0⟩, hsub, hdeg⟩
  refine ⟨liftSet p S, liftGraph p H, ⟨succAbove p u0, ?_⟩, ?_, ?_⟩
  · rw [liftSet_succAbove]; exact hu0
  · intro x y hxy
    by_cases hx1 : x.val < p.val
    · by_cases hy1 : y.val < p.val
      · have hxy' : H.adj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ = true := by
          simpa [liftGraph, hx1, hy1] using hxy
        have hg := hsub ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ hxy'
        have hsx : succAbove p ⟨x.val, by omega⟩ = x := by unfold succAbove; simp [hx1]
        have hsy : succAbove p ⟨y.val, by omega⟩ = y := by unfold succAbove; simp [hy1]
        simpa [deleteVertex, hsx, hsy] using hg
      · by_cases hy2 : y.val = p.val
        · simp [liftGraph, hx1, hy2] at hxy
        · have hxy' : H.adj ⟨x.val, by omega⟩ ⟨y.val - 1, by omega⟩ = true := by
            simpa [liftGraph, hx1, hy1, hy2] using hxy
          have hg := hsub ⟨x.val, by omega⟩ ⟨y.val - 1, by omega⟩ hxy'
          have hsx : succAbove p ⟨x.val, by omega⟩ = x := by unfold succAbove; simp [hx1]
          have hsy : succAbove p ⟨y.val - 1, by omega⟩ = y := by
            unfold succAbove
            have hny : ¬ (y.val - 1 < p.val) := by omega
            simp only [hny, ↓reduceIte]
            exact Fin.ext (by dsimp; omega)
          simpa [deleteVertex, hsx, hsy] using hg
    · by_cases hx2 : x.val = p.val
      · simp [liftGraph, hx2] at hxy
      · by_cases hy1 : y.val < p.val
        · have hxy' : H.adj ⟨x.val - 1, by omega⟩ ⟨y.val, by omega⟩ = true := by
            simpa [liftGraph, hx1, hx2, hy1] using hxy
          have hg := hsub ⟨x.val - 1, by omega⟩ ⟨y.val, by omega⟩ hxy'
          have hsx : succAbove p ⟨x.val - 1, by omega⟩ = x := by
            unfold succAbove
            have hnx : ¬ (x.val - 1 < p.val) := by omega
            simp only [hnx, ↓reduceIte]
            exact Fin.ext (by dsimp; omega)
          have hsy : succAbove p ⟨y.val, by omega⟩ = y := by unfold succAbove; simp [hy1]
          simpa [deleteVertex, hsx, hsy] using hg
        · by_cases hy2 : y.val = p.val
          · simp [liftGraph, hx1, hx2, hy2] at hxy
          · have hxy' : H.adj ⟨x.val - 1, by omega⟩ ⟨y.val - 1, by omega⟩ = true := by
              simpa [liftGraph, hx1, hx2, hy1, hy2] using hxy
            have hg := hsub ⟨x.val - 1, by omega⟩ ⟨y.val - 1, by omega⟩ hxy'
            have hsx : succAbove p ⟨x.val - 1, by omega⟩ = x := by
              unfold succAbove
              have hnx : ¬ (x.val - 1 < p.val) := by omega
              simp only [hnx, ↓reduceIte]
              exact Fin.ext (by dsimp; omega)
            have hsy : succAbove p ⟨y.val - 1, by omega⟩ = y := by
              unfold succAbove
              have hny : ¬ (y.val - 1 < p.val) := by omega
              simp only [hny, ↓reduceIte]
              exact Fin.ext (by dsimp; omega)
            simpa [deleteVertex, hsx, hsy] using hg
  · intro x hx
    have hex : ∃ i : Fin n, succAbove p i = x := by
      by_cases hx1 : x.val < p.val
      · exact ⟨⟨x.val, by omega⟩, by unfold succAbove; simp [hx1]⟩
      · by_cases hx2 : x.val = p.val
        · have hxp : x = p := Fin.ext hx2
          rw [hxp, liftSet_self] at hx
          cases hx
        · refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
          unfold succAbove
          have hnx : ¬ (x.val - 1 < p.val) := by omega
          simp only [hnx, ↓reduceIte]
          exact Fin.ext (by dsimp; omega)
    rcases hex with ⟨i, rfl⟩
    rw [liftSet_succAbove] at hx
    unfold degOn
    rw [countP_finList_succAbove p]
    · have hfun : (fun j : Fin n => liftSet p S (succAbove p j) && (liftGraph p H).adj (succAbove p i) (succAbove p j)) =
          (fun j : Fin n => S j && H.adj i j) := by
        funext j
        rw [liftSet_succAbove, liftGraph_succAbove]
      rw [hfun]
      exact hdeg i hx
    · simp [liftSet_self]

theorem deleteAnyVertex_preserves_erdos585 {n : Nat} (G : SimpleGraph (n + 1)) (p : Fin (n + 1))
    (hno4 : ¬ Has4RegSubgraph G) :
    ¬ HasTwoEdgeDisjoint2RegOnSameVertices (deleteVertex G p) :=
  no4reg_implies_no_two_disjoint_2reg (deleteVertex G p) (deleteAnyVertex_preserves_no4reg G p hno4)

#print axioms unionOfTwoDisjoint2RegIs4Reg
#print axioms no4reg_implies_no_two_disjoint_2reg
#print axioms deleteAnyVertex_preserves_no4reg
#print axioms deleteAnyVertex_preserves_erdos585

end Erdos585TwoCycleBridge
