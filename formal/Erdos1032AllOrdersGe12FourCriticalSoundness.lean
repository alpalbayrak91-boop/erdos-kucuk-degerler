/-!
# Erdos Problem #1032: Consecutive 4-Regular 4-Critical Seed Basis (n = 12..22)
# and Constructive All-Order Hajos Semigroup Closure (forall n >= 12)

Pure `Init` Lean 4.36.0 formalization (`--trust=0 -DwarningAsError=true`).
Zero `Mathlib`, zero `sorryAx`, zero `Lean.ofReduceBool`. All 11 seed witnesses are
verified by pure kernel reduction (`rfl`) over unit-propagating 3-coloring refutation
trees (`UPTree`) and binary-trie edge-deletion witnesses (`BTrie Col3`), without `decide`.

## What this file proves (unconditionally, zero unproved hypotheses):
1. `evalUP_sound` & `seedNon3Col_sound`: Universal soundness of unit-propagating 3-coloring
   refutation trees after root color-symmetry normalization on `(0, y0)`.
2. `checkAllDelB_sound`: Universal soundness of binary-trie 3-coloring witnesses proving
   `Has3Col (eraseIdx edges i)` for every `0 <= i < edges.length`.
3. `seed12` .. `seed22` & `seed12_is_4regular` .. `seed22_is_4regular`: Explicit kernel-verified
   4-regular (`deg = 4` at every vertex, `m = 2n` edges) simple edge-4-critical graphs for all
   11 consecutive orders `n = 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22` (including 7 new
   4-regular 4-critical witnesses for `n = 16..22`).
4. `hajosRaw_properties` & `joinWithS12`: Constructive universal Hajos-join theorem proving
   that joining two simple edge-4-critical graphs with `minDeg >= 4` yields a simple
   (`NoDupEdges`, `u < v < n1 + n2 - 1`) edge-4-critical graph with `minDeg >= 4`.
5. `erdos1032_explicit_four_critical_min_deg_four_all_n_ge_12`: For EVERY integer `n >= 12`
   (closing all 18 open orders `15..22, 28..33, 41..44` below `n = 56`), `erdos1032Graph n`
   constructs an explicit `n`-vertex simple proper-subgraph 4-critical (both edge-4-critical
   and vertex-deletion 3-colorable) graph with minimum degree `>= 4`.

## What this file does NOT prove:
- Does NOT resolve the open asymptotic question `Erdos1032.erdos_1032` (whether `delta(G) >= c * n`
  holds for infinitely many `n` and a fixed constant `c > 0`).
- Does NOT prove the converse small-order upper bound `g(n) <= 3` for `4 <= n <= 11` (known via
  Bickle-McKay Theorem 2.1) or upper bounds on `g(n)` for `n >= 15`.
-/
set_option autoImplicit false

namespace AlpLab.Konu12.Erdos1032AllGe12

inductive Col3 where
  | c0 | c1 | c2

abbrev Edge := Nat × Nat

def eqCol : Col3 → Col3 → Bool
  | .c0, .c0 => true | .c1, .c1 => true | .c2, .c2 => true | _, _ => false

def neqCol : Col3 → Col3 → Bool
  | .c0, .c0 => false | .c1, .c1 => false | .c2, .c2 => false | _, _ => true

theorem eqCol_sound {x y : Col3} (h : eqCol x y = true) : x = y := by
  cases x <;> cases y <;> first | rfl | nomatch h

theorem neqCol_sound {x y : Col3} (h : neqCol x y = true) : x ≠ y := by
  intro heq; subst heq; cases x <;> nomatch h

def eraseIdx {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, k + 1 => x :: eraseIdx xs k

def deleteVertexEdges (es : List Edge) (w : Nat) : List Edge :=
  es.filter (fun e => !(e.1 == w || e.2 == w))

def incEdge (e : Edge) (w : Nat) : Nat :=
  (if e.1 = w then 1 else 0) + (if e.2 = w then 1 else 0)

def degOf : List Edge → Nat → Nat
  | [], _ => 0
  | e :: es, w => incEdge e w + degOf es w

def NoDupEdges : List Edge → Prop
  | [] => True
  | e :: es => e ∉ es ∧ NoDupEdges es

def Valid3Col (edges : List Edge) (c : Nat → Col3) : Prop :=
  ∀ e, e ∈ edges → c e.1 ≠ c e.2

def Has3Col (edges : List Edge) : Prop :=
  ∃ c, Valid3Col edges c

def IsEdge4Critical (edges : List Edge) : Prop :=
  ¬ Has3Col edges ∧ ∀ i, i < edges.length → Has3Col (eraseIdx edges i)

structure Good4CritGraph where
  n : Nat
  y0 : Nat
  rest : List Edge
  h_y0_pos : 0 < y0
  h_y0_lt : y0 < n
  h_rest_bounds : ∀ e, e ∈ rest → e.1 < e.2 ∧ e.2 < n
  h_nodup : NoDupEdges ((0, y0) :: rest)
  h_crit : IsEdge4Critical ((0, y0) :: rest)
  h_mindeg : ∀ v, v < n → 4 ≤ degOf ((0, y0) :: rest) v

def Good4CritGraph.edges (G : Good4CritGraph) : List Edge :=
  (0, G.y0) :: G.rest

/-! ## Section 1: Binary Trie & Unit-Propagating RefTree Soundness -/

inductive BTrie (α : Type) where
  | leaf (val : α)
  | node (l r : BTrie α)

def getAt {α : Type} (d : α) : BTrie α → List Bool → α
  | .leaf v, _ => v
  | .node _ _, [] => d
  | .node l r, b :: bs => if b then getAt d r bs else getAt d l bs

def setAt {α : Type} : BTrie α → List Bool → α → BTrie α
  | _, [], x => .leaf x
  | .leaf d, b :: bs, x =>
      if b then .node (.leaf d) (setAt (.leaf d) bs x)
      else .node (setAt (.leaf d) bs x) (.leaf d)
  | .node l r, b :: bs, x =>
      if b then .node l (setAt r bs x)
      else .node (setAt l bs x) r

theorem getAt_setAt_same {α : Type} (d : α) (t : BTrie α) (bs : List Bool) (x : α) :
    getAt d (setAt t bs x) bs = x := by
  induction bs generalizing t with
  | nil => rfl
  | cons b tl ih => cases t <;> cases b <;> simp [setAt, getAt, ih]

theorem getAt_setAt_ne {α : Type} (d : α) (t : BTrie α) (bs1 bs2 : List Bool) (x : α)
    (hlen : bs1.length = bs2.length) (hne : bs1 ≠ bs2) :
    getAt d (setAt t bs1 x) bs2 = getAt d t bs2 := by
  induction bs1 generalizing t bs2 with
  | nil =>
      cases bs2 with
      | nil => exact False.elim (hne rfl)
      | cons _ _ => cases hlen
  | cons b1 tl1 ih =>
      cases bs2 with
      | nil => cases hlen
      | cons b2 tl2 =>
          simp only [List.length_cons] at hlen
          have htl_len : tl1.length = tl2.length := by omega
          by_cases hb : b1 = b2
          · subst hb
            have htl_ne : tl1 ≠ tl2 := fun h => hne (congrArg (List.cons b1) h)
            cases t <;> cases b1 <;> simp [setAt, getAt, ih _ _ htl_len htl_ne]
          · cases t <;> cases b1 <;> cases b2 <;>
            first | exact False.elim (hb rfl) | rfl

def eqBool (x y : Bool) : Bool := if x then y else !y

def eqLB : List Bool → List Bool → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqBool x y && eqLB xs ys
  | _, _ => false

theorem eqLB_sound {a b : List Bool} (h : eqLB a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => cases h
  | cons x xs ih =>
      cases b with
      | nil => cases h
      | cons y ys =>
          simp only [eqLB, Bool.and_eq_true] at h
          have hxy : x = y := by cases x <;> cases y <;> first | rfl | cases h.1
          subst hxy
          exact congrArg (List.cons x) (ih h.2)

def len5 : List Bool → Bool
  | [_, _, _, _, _] => true
  | _ => false

theorem len5_length {bs : List Bool} (h : len5 bs = true) : bs.length = 5 := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩ <;> first | rfl | cases h

def toNatB5 : List Bool → Nat
  | [b0, b1, b2, b3, b4] =>
      (if b0 then 16 else 0) + (if b1 then 8 else 0) +
      (if b2 then 4 else 0) + (if b3 then 2 else 0) + (if b4 then 1 else 0)
  | _ => 32

def B0 : List Bool := [false,false,false,false,false]
def B1 : List Bool := [false,false,false,false,true]
def B2 : List Bool := [false,false,false,true,false]
def B3 : List Bool := [false,false,false,true,true]
def B4 : List Bool := [false,false,true,false,false]
def B5 : List Bool := [false,false,true,false,true]
def B6 : List Bool := [false,false,true,true,false]
def B7 : List Bool := [false,false,true,true,true]
def B8 : List Bool := [false,true,false,false,false]
def B9 : List Bool := [false,true,false,false,true]
def B10 : List Bool := [false,true,false,true,false]
def B11 : List Bool := [false,true,false,true,true]
def B12 : List Bool := [false,true,true,false,false]
def B13 : List Bool := [false,true,true,false,true]
def B14 : List Bool := [false,true,true,true,false]
def B15 : List Bool := [false,true,true,true,true]
def B16 : List Bool := [true,false,false,false,false]
def B17 : List Bool := [true,false,false,false,true]
def B18 : List Bool := [true,false,false,true,false]
def B19 : List Bool := [true,false,false,true,true]
def B20 : List Bool := [true,false,true,false,false]
def B21 : List Bool := [true,false,true,false,true]
def B22 : List Bool := [true,false,true,true,false]
def B23 : List Bool := [true,false,true,true,true]
def B24 : List Bool := [true,true,false,false,false]
def B25 : List Bool := [true,true,false,false,true]
def B26 : List Bool := [true,true,false,true,false]
def B27 : List Bool := [true,true,false,true,true]
def B28 : List Bool := [true,true,true,false,false]
def B29 : List Bool := [true,true,true,false,true]
def B30 : List Bool := [true,true,true,true,false]
def B31 : List Bool := [true,true,true,true,true]

def natToB5 : Nat → List Bool
  | 0 => B0 | 1 => B1 | 2 => B2 | 3 => B3 | 4 => B4 | 5 => B5 | 6 => B6 | 7 => B7
  | 8 => B8 | 9 => B9 | 10 => B10 | 11 => B11 | 12 => B12 | 13 => B13 | 14 => B14 | 15 => B15
  | 16 => B16 | 17 => B17 | 18 => B18 | 19 => B19 | 20 => B20 | 21 => B21 | 22 => B22 | 23 => B23
  | 24 => B24 | 25 => B25 | 26 => B26 | 27 => B27 | 28 => B28 | 29 => B29 | 30 => B30 | _ => B31

theorem natToB5_toNatB5 {bs : List Bool} (h : len5 bs = true) : natToB5 (toNatB5 bs) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩ <;> try cases h
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

def eqOptCol : Option Col3 → Option Col3 → Bool
  | some .c0, some .c0 => true
  | some .c1, some .c1 => true
  | some .c2, some .c2 => true
  | _, _ => false

def otherCol : Option Col3 → Option Col3 → Col3 → Bool
  | some .c0, some .c1, .c2 => true
  | some .c1, some .c0, .c2 => true
  | some .c0, some .c2, .c1 => true
  | some .c2, some .c0, .c1 => true
  | some .c1, some .c2, .c0 => true
  | some .c2, some .c1, .c0 => true
  | _, _, _ => false

theorem otherCol_forces {o1 o2 : Option Col3} {k cv : Col3}
    (ho : otherCol o1 o2 k = true)
    (h1 : ∀ col, o1 = some col → cv ≠ col)
    (h2 : ∀ col, o2 = some col → cv ≠ col) : cv = k := by
  cases o1 with
  | none => nomatch ho
  | some x1 =>
      cases o2 with
      | none => cases x1 <;> nomatch ho
      | some x2 =>
          have hn1 := h1 x1 rfl
          have hn2 := h2 x2 rfl
          cases x1 <;> cases x2 <;> cases k <;> cases cv <;>
          first | rfl | exact False.elim (hn1 rfl) | exact False.elim (hn2 rfl) | nomatch ho

def getNbrCol (etrie : BTrie (Option (List Bool × List Bool))) (st : BTrie (Option Col3))
    (v : List Bool) (ei : List Bool) : Option Col3 :=
  match getAt none etrie ei with
  | none => none
  | some (a, b) => if eqLB a v then getAt none st b else if eqLB b v then getAt none st a else none

inductive UPTree where
  | C (ei : List Bool)
  | U (v eA eB : List Bool) (k : Col3) (sub : UPTree)
  | S (v : List Bool) (t0 t1 t2 : UPTree)

def evalUP (etrie : BTrie (Option (List Bool × List Bool))) (st : BTrie (Option Col3)) : UPTree → Bool
  | .C ei =>
      match getAt none etrie ei with
      | none => false
      | some (u, v) => eqOptCol (getAt none st u) (getAt none st v)
  | .U v eA eB k sub =>
      len5 v &&
      otherCol (getNbrCol etrie st v eA) (getNbrCol etrie st v eB) k &&
      evalUP etrie (setAt st v (some k)) sub
  | .S v t0 t1 t2 =>
      len5 v &&
      evalUP etrie (setAt st v (some .c0)) t0 &&
      evalUP etrie (setAt st v (some .c1)) t1 &&
      evalUP etrie (setAt st v (some .c2)) t2

def memEdgeB (u v : List Bool) : List (List Bool × List Bool) → Bool
  | [] => false
  | (a, b) :: rest => (eqLB u a && eqLB v b) || memEdgeB u v rest

theorem memEdgeB_sound {u v : List Bool} {es : List (List Bool × List Bool)}
    (h : memEdgeB u v es = true) : (u, v) ∈ es := by
  induction es with
  | nil => cases h
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      simp only [memEdgeB, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨h1, h2⟩ | htl
      · rw [eqLB_sound h1, eqLB_sound h2]; exact List.Mem.head _
      · exact List.Mem.tail _ (ih htl)

def validETrie (esB : List (List Bool × List Bool)) : BTrie (Option (List Bool × List Bool)) → Bool
  | .leaf none => true
  | .leaf (some (u, v)) => len5 u && len5 v && memEdgeB u v esB
  | .node l r => validETrie esB l && validETrie esB r

theorem validETrie_getAt {esB : List (List Bool × List Bool)}
    {et : BTrie (Option (List Bool × List Bool))} (hv : validETrie esB et = true)
    (ei : List Bool) {u v : List Bool} (hg : getAt none et ei = some (u, v)) :
    len5 u = true ∧ len5 v = true ∧ (u, v) ∈ esB := by
  induction et generalizing ei with
  | leaf val =>
      cases val with
      | none => simp [getAt] at hg
      | some p =>
          rcases p with ⟨a, b⟩
          simp only [getAt] at hg
          injection hg with hp
          injection hp with ha hb
          subst ha; subst hb
          simp only [validETrie, Bool.and_eq_true] at hv
          exact ⟨hv.1.1, hv.1.2, memEdgeB_sound hv.2⟩
  | node l r ihl ihr =>
      cases ei with
      | nil => simp [getAt] at hg
      | cons b bs =>
          simp only [validETrie, Bool.and_eq_true] at hv
          cases b <;> simp only [getAt] at hg
          · exact ihl hv.1 bs hg
          · exact ihr hv.2 bs hg

def mapToNatEdges : List (List Bool × List Bool) → List Edge
  | [] => []
  | (u, v) :: rest => (toNatB5 u, toNatB5 v) :: mapToNatEdges rest

theorem mem_mapToNatEdges {u v : List Bool} {esB : List (List Bool × List Bool)}
    (h : (u, v) ∈ esB) : (toNatB5 u, toNatB5 v) ∈ mapToNatEdges esB := by
  induction esB with
  | nil => cases h
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      cases h with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (ih ht)

def ConsistentTrie (st : BTrie (Option Col3)) (c : Nat → Col3) : Prop :=
  ∀ bs : List Bool, len5 bs = true →
    match getAt none st bs with
    | none => True
    | some k => c (toNatB5 bs) = k

theorem setAt_consistent {st : BTrie (Option Col3)} {c : Nat → Col3}
    (hc : ConsistentTrie st c) {v : List Bool} (hv : len5 v = true)
    (k : Col3) (hcv : c (toNatB5 v) = k) : ConsistentTrie (setAt st v (some k)) c := by
  intro bs hbs
  by_cases heq : v = bs
  · subst heq; rw [getAt_setAt_same]; exact hcv
  · have hlen : v.length = bs.length := by rw [len5_length hv, len5_length hbs]
    rw [getAt_setAt_ne none st v bs (some k) hlen heq]
    exact hc bs hbs

theorem getNbrCol_sound {esB : List (List Bool × List Bool)}
    {et : BTrie (Option (List Bool × List Bool))} {st : BTrie (Option Col3)} {c : Nat → Col3}
    (hvet : validETrie esB et = true)
    (hcol : Valid3Col (mapToNatEdges esB) c)
    (hcons : ConsistentTrie st c)
    {v ei : List Bool} {col : Col3}
    (hgn : getNbrCol et st v ei = some col) : c (toNatB5 v) ≠ col := by
  simp only [getNbrCol] at hgn
  cases hg : getAt none et ei with
  | none => rw [hg] at hgn; cases hgn
  | some p =>
      rcases p with ⟨a, b⟩
      rw [hg] at hgn; simp only at hgn
      have ⟨hla, hlb, hmem⟩ := validETrie_getAt hvet ei hg
      have hedge := hcol (toNatB5 a, toNatB5 b) (mem_mapToNatEdges hmem)
      by_cases hav : eqLB a v = true
      · rw [hav] at hgn; simp only [ite_true] at hgn
        have haeq : a = v := eqLB_sound hav
        subst haeq
        have hcb := hcons b hlb
        rw [hgn] at hcb
        intro heq; exact hedge (heq.trans hcb.symm)
      · rw [Bool.eq_false_iff.mpr hav] at hgn; simp only [Bool.false_eq_true, ite_false] at hgn
        by_cases hbv : eqLB b v = true
        · rw [hbv] at hgn; simp only [ite_true] at hgn
          have hbeq : b = v := eqLB_sound hbv
          subst hbeq
          have hca := hcons a hla
          rw [hgn] at hca
          intro heq; exact hedge (hca.trans heq.symm)
        · rw [Bool.eq_false_iff.mpr hbv] at hgn; cases hgn

theorem evalUP_sound {esB : List (List Bool × List Bool)}
    {et : BTrie (Option (List Bool × List Bool))} {c : Nat → Col3}
    (hvet : validETrie esB et = true)
    (hcol : Valid3Col (mapToNatEdges esB) c) :
    ∀ (t : UPTree) (st : BTrie (Option Col3)),
      ConsistentTrie st c → evalUP et st t = true → False := by
  intro t
  induction t with
  | C ei =>
      intro st hcons hev
      simp only [evalUP] at hev
      cases hg : getAt none et ei with
      | none => rw [hg] at hev; cases hev
      | some p =>
          rcases p with ⟨u, v⟩
          rw [hg] at hev; simp only at hev
          have ⟨hlu, hlv, hmem⟩ := validETrie_getAt hvet ei hg
          have hedge := hcol (toNatB5 u, toNatB5 v) (mem_mapToNatEdges hmem)
          have hcu := hcons u hlu
          have hcv := hcons v hlv
          cases hgu : getAt none st u with
          | none => rw [hgu] at hev; cases hev
          | some ku =>
              rw [hgu] at hev hcu
              cases hgv : getAt none st v with
              | none => rw [hgv] at hev; cases ku <;> cases hev
              | some kv =>
                  rw [hgv] at hev hcv
                  have hk : ku = kv := by unfold eqOptCol at hev; cases ku <;> cases kv <;> first | rfl | cases hev
                  exact hedge (hcu.trans (hk.trans hcv.symm))
  | U v eA eB k sub ih =>
      intro st hcons hev
      simp only [evalUP, Bool.and_eq_true] at hev
      rcases hev with ⟨⟨hv5, hoth⟩, hsub⟩
      have hforced : c (toNatB5 v) = k :=
        otherCol_forces hoth
          (fun col h1 => getNbrCol_sound hvet hcol hcons h1)
          (fun col h2 => getNbrCol_sound hvet hcol hcons h2)
      exact ih (setAt st v (some k)) (setAt_consistent hcons hv5 k hforced) hsub
  | S v t0 t1 t2 ih0 ih1 ih2 =>
      intro st hcons hev
      simp only [evalUP, Bool.and_eq_true] at hev
      rcases hev with ⟨⟨⟨hv5, he0⟩, he1⟩, he2⟩
      cases hcv : c (toNatB5 v) with
      | c0 => exact ih0 (setAt st v (some .c0)) (setAt_consistent hcons hv5 .c0 hcv) he0
      | c1 => exact ih1 (setAt st v (some .c1)) (setAt_consistent hcons hv5 .c1 hcv) he1
      | c2 => exact ih2 (setAt st v (some .c2)) (setAt_consistent hcons hv5 .c2 hcv) he2

def normCol3 (a b x : Col3) : Col3 :=
  if eqCol x a then .c0 else if eqCol x b then .c1 else .c2

theorem normCol3_inj {a b x y : Col3} (hab : a ≠ b) (hxy : x ≠ y) :
    normCol3 a b x ≠ normCol3 a b y := by
  intro heq
  unfold normCol3 at heq
  cases a <;> cases b <;> cases x <;> cases y <;>
  first | exact hab rfl | exact hxy rfl | cases heq

theorem normCol3_first (a b : Col3) : normCol3 a b a = .c0 := by
  cases a <;> cases b <;> rfl

theorem normCol3_second {a b : Col3} (hab : a ≠ b) : normCol3 a b b = .c1 := by
  cases a <;> cases b <;> first | exact False.elim (hab rfl) | rfl

def initSt (y0 : List Bool) : BTrie (Option Col3) :=
  setAt (setAt (.leaf none) B0 (some .c0)) y0 (some .c1)

theorem emptyTrie_consistent (c : Nat → Col3) : ConsistentTrie (.leaf none) c := by
  intro _ _; simp [getAt]

def checkProperB (es : List (List Bool × List Bool)) (wt : BTrie Col3) : Bool :=
  match es with
  | [] => true
  | (u, v) :: rest => neqCol (getAt .c0 wt u) (getAt .c0 wt v) && checkProperB rest wt

def checkAllDelB (es : List (List Bool × List Bool)) : Nat → List (BTrie Col3) → Bool
  | _, [] => true
  | idx, wt :: ws => checkProperB (eraseIdx es idx) wt && checkAllDelB es (idx + 1) ws

def allLen5Pairs : List (List Bool × List Bool) → Bool
  | [] => true
  | (u, v) :: rest => len5 u && len5 v && allLen5Pairs rest

theorem eraseIdx_mapToNatEdges (esB : List (List Bool × List Bool)) (i : Nat) :
    eraseIdx (mapToNatEdges esB) i = mapToNatEdges (eraseIdx esB i) := by
  induction esB generalizing i with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨u, v⟩
      cases i with
      | zero => rfl
      | succ k => simp [mapToNatEdges, eraseIdx, ih]

theorem allLen5Pairs_eraseIdx {esB : List (List Bool × List Bool)}
    (h : allLen5Pairs esB = true) (i : Nat) : allLen5Pairs (eraseIdx esB i) = true := by
  induction esB generalizing i with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨u, v⟩
      simp only [allLen5Pairs, Bool.and_eq_true] at h
      cases i with
      | zero => exact h.2
      | succ k => simp [eraseIdx, allLen5Pairs, h.1.1, h.1.2, ih h.2 k]

theorem checkProperB_sound {es : List (List Bool × List Bool)} {wt : BTrie Col3}
    (hl5 : allLen5Pairs es = true) (hp : checkProperB es wt = true) :
    Has3Col (mapToNatEdges es) := by
  refine ⟨fun x => getAt .c0 wt (natToB5 x), ?_⟩
  induction es with
  | nil => intro e he; cases he
  | cons hd tl ih =>
      rcases hd with ⟨u, v⟩
      simp only [allLen5Pairs, checkProperB, Bool.and_eq_true] at hl5 hp
      intro e he
      cases he with
      | head =>
          simp only
          rw [natToB5_toNatB5 hl5.1.1, natToB5_toNatB5 hl5.1.2]
          exact neqCol_sound hp.1
      | tail _ het => exact ih hl5.2 hp.2 e het

theorem checkAllDelB_sound {esB : List (List Bool × List Bool)} (hl5 : allLen5Pairs esB = true) :
    ∀ (idx : Nat) (ws : List (BTrie Col3)),
      checkAllDelB esB idx ws = true →
      ∀ k, k < ws.length → Has3Col (eraseIdx (mapToNatEdges esB) (idx + k)) := by
  intro idx ws
  induction ws generalizing idx with
  | nil => intro _ k hk; cases hk
  | cons wt rest ih =>
      intro hchk k hk
      simp only [checkAllDelB, Bool.and_eq_true] at hchk
      cases k with
      | zero =>
          have h0 : idx + 0 = idx := by omega
          rw [h0, eraseIdx_mapToNatEdges]
          exact checkProperB_sound (allLen5Pairs_eraseIdx hl5 idx) hchk.1
      | succ j =>
          simp only [List.length_cons] at hk
          have hj : idx + (j + 1) = (idx + 1) + j := by omega
          rw [hj]
          exact ih (idx + 1) hchk.2 j (by omega)


/-! ## Section 2: Seed Certification Constructor -/

def edgeNotMem (e : Edge) : List Edge → Bool
  | [] => true
  | x :: xs => (!(e.1 == x.1 && e.2 == x.2)) && edgeNotMem e xs

def edgesStrictAndSimple (n : Nat) : List Edge → Bool
  | [] => true
  | e :: es => (e.1 < e.2) && (e.2 < n) && edgeNotMem e es && edgesStrictAndSimple n es

def checkExactReg4 (edges : List Edge) : Nat → Bool
  | 0 => true
  | k + 1 => (degOf edges k == 4) && checkExactReg4 edges k

theorem edgeNotMem_sound {e : Edge} {es : List Edge}
    (h : edgeNotMem e es = true) : e ∉ es := by
  induction es with
  | nil => intro hm; cases hm
  | cons hd tl ih =>
      rcases hd with ⟨x1, x2⟩
      simp only [edgeNotMem, Bool.and_eq_true, Bool.not_eq_true'] at h
      intro hm
      cases hm with
      | head => simp at h
      | tail _ hmt => exact ih h.2 hmt

theorem edgesStrictAndSimple_sound {n : Nat} {edges : List Edge}
    (hwf : edgesStrictAndSimple n edges = true) :
    (∀ e, e ∈ edges → e.1 < e.2 ∧ e.2 < n) ∧ NoDupEdges edges := by
  induction edges with
  | nil => exact And.intro (fun _ he => nomatch he) trivial
  | cons hd tl ih =>
      simp only [edgesStrictAndSimple, Bool.and_eq_true, decide_eq_true_eq] at hwf
      rcases hwf with ⟨⟨⟨h1, h2⟩, hnm⟩, htl⟩
      rcases ih htl with ⟨hb, hnd⟩
      refine ⟨?_, ⟨edgeNotMem_sound hnm, hnd⟩⟩
      intro e he; cases he with | head => exact ⟨h1, h2⟩ | tail _ het => exact hb e het

theorem checkExactReg4_sound {edges : List Edge} :
    ∀ (m : Nat), checkExactReg4 edges m = true → ∀ v, v < m → degOf edges v = 4 := by
  intro m
  induction m with
  | zero => intro _ v hv; cases hv
  | succ k ih =>
      intro hchk v hv
      simp only [checkExactReg4, Bool.and_eq_true] at hchk
      by_cases hvk : v = k
      · subst hvk; exact LawfulBEq.eq_of_beq hchk.1
      · exact ih hchk.2 v (by omega)

theorem seedNon3Col_sound {y0B : List Bool} {esB : List (List Bool × List Bool)}
    {et : BTrie (Option (List Bool × List Bool))} {tr : UPTree}
    (hy0_5 : len5 y0B = true)
    (hhead : (0, toNatB5 y0B) ∈ mapToNatEdges esB)
    (hvet : validETrie esB et = true)
    (hev : evalUP et (initSt y0B) tr = true) :
    ¬ Has3Col (mapToNatEdges esB) := by
  intro hhas
  rcases hhas with ⟨c, hc⟩
  have hne0 : c 0 ≠ c (toNatB5 y0B) := hc (0, toNatB5 y0B) hhead
  let c' : Nat → Col3 := fun x => normCol3 (c 0) (c (toNatB5 y0B)) (c x)
  have hc' : Valid3Col (mapToNatEdges esB) c' :=
    fun e he => normCol3_inj hne0 (hc e he)
  have hc0 : c' (toNatB5 B0) = .c0 := normCol3_first (c 0) (c (toNatB5 y0B))
  have hcy0 : c' (toNatB5 y0B) = .c1 := normCol3_second hne0
  have hst1 : ConsistentTrie (setAt (.leaf none) B0 (some .c0)) c' :=
    setAt_consistent (emptyTrie_consistent c') rfl .c0 hc0
  have hst2 : ConsistentTrie (initSt y0B) c' :=
    setAt_consistent hst1 hy0_5 .c1 hcy0
  exact evalUP_sound hvet hc' tr (initSt y0B) hst2 hev

def mkGoodSeed (n y0 : Nat) (y0B : List Bool) (rest : List Edge)
    (esB : List (List Bool × List Bool))
    (et : BTrie (Option (List Bool × List Bool)))
    (tr : UPTree) (ws : List (BTrie Col3))
    (hy0_eq : toNatB5 y0B = y0)
    (hy0_5 : len5 y0B = true)
    (hmap : mapToNatEdges esB = (0, y0) :: rest)
    (hl5 : allLen5Pairs esB = true)
    (hvet : validETrie esB et = true)
    (hwf : edgesStrictAndSimple n ((0, y0) :: rest) = true)
    (hreg : checkExactReg4 ((0, y0) :: rest) n = true)
    (href : evalUP et (initSt y0B) tr = true)
    (hwlen : ws.length = ((0, y0) :: rest).length)
    (hdel : checkAllDelB esB 0 ws = true) : Good4CritGraph :=
  let hs := edgesStrictAndSimple_sound hwf
  have hy0b := hs.1 (0, y0) (List.Mem.head _)
  have hhead : (0, toNatB5 y0B) ∈ mapToNatEdges esB := by
    rw [hmap, hy0_eq]; exact List.Mem.head _
  have hnot3 : ¬ Has3Col ((0, y0) :: rest) := by
    rw [← hmap]
    exact seedNon3Col_sound hy0_5 hhead hvet href
  have hcrit_del : ∀ i, i < ((0, y0) :: rest).length → Has3Col (eraseIdx ((0, y0) :: rest) i) := by
    intro i hi
    rw [← hmap]
    have hd := checkAllDelB_sound hl5 0 ws hdel i (by omega)
    rw [Nat.zero_add] at hd; exact hd
  {
    n := n
    y0 := y0
    rest := rest
    h_y0_pos := hy0b.1
    h_y0_lt := hy0b.2
    h_rest_bounds := fun e he => hs.1 e (List.Mem.tail _ he)
    h_nodup := hs.2
    h_crit := ⟨hnot3, hcrit_del⟩
    h_mindeg := fun v hv => by
      have hd := checkExactReg4_sound n hreg v hv
      omega
  }

/-! ## Section 3: Universal Constructive Hajos-Join Preservation -/

def shiftV (n1 v : Nat) : Nat :=
  if v = 0 then 0 else n1 + v - 1

def mapEdges (n1 : Nat) : List Edge → List Edge
  | [] => []
  | (u, v) :: es => (shiftV n1 u, shiftV n1 v) :: mapEdges n1 es

def swapCol (a b x : Col3) : Col3 :=
  if eqCol x a then b else if eqCol x b then a else x

theorem swapCol_self (a b : Col3) : swapCol a b b = a := by
  cases a <;> cases b <;> rfl

theorem swapCol_invol (a b x : Col3) : swapCol a b (swapCol a b x) = x := by
  cases a <;> cases b <;> cases x <;> rfl

theorem swapCol_inj {a b x y : Col3} (hxy : x ≠ y) : swapCol a b x ≠ swapCol a b y := by
  intro heq
  have := congrArg (swapCol a b) heq
  rw [swapCol_invol, swapCol_invol] at this
  exact hxy this

def glueCol (n1 : Nat) (c1 c2' : Nat → Col3) (w : Nat) : Col3 :=
  if w < n1 then c1 w else c2' (w - n1 + 1)

theorem glueCol_lt {n1 w : Nat} (hw : w < n1) (c1 c2' : Nat → Col3) :
    glueCol n1 c1 c2' w = c1 w := by
  simp [glueCol, hw]

theorem glueCol_shiftV {n1 : Nat} (hn1 : 1 ≤ n1) {c1 c2' : Nat → Col3}
    (h0 : c2' 0 = c1 0) (v : Nat) :
    glueCol n1 c1 c2' (shiftV n1 v) = c2' v := by
  unfold shiftV glueCol
  by_cases hv : v = 0
  · subst hv; simp [show 0 < n1 by omega, h0]
  · simp [hv, show ¬(n1 + v - 1 < n1) by omega, show n1 + v - 1 - n1 + 1 = v by omega]

theorem shiftV_inj {n1 a b : Nat} (hn1 : 2 ≤ n1)
    (heq : shiftV n1 a = shiftV n1 b) : a = b := by
  unfold shiftV at heq
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp only [ha, hb, ite_true, ite_false] at heq <;> omega

theorem mem_mapEdges_of_mem (n1 : Nat) {e : Edge} {es : List Edge} (he : e ∈ es) :
    (shiftV n1 e.1, shiftV n1 e.2) ∈ mapEdges n1 es := by
  induction es with
  | nil => cases he
  | cons hd tl ih =>
      rcases hd with ⟨u, v⟩
      cases he with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (ih ht)

theorem of_mem_mapEdges {n1 : Nat} {p : Edge} {es : List Edge}
    (hp : p ∈ mapEdges n1 es) : ∃ e, e ∈ es ∧ p = (shiftV n1 e.1, shiftV n1 e.2) := by
  induction es with
  | nil => cases hp
  | cons hd tl ih =>
      rcases hd with ⟨u, v⟩
      cases hp with
      | head => exact ⟨(u, v), List.Mem.head _, rfl⟩
      | tail _ ht =>
          rcases ih ht with ⟨e, he, hpe⟩
          exact ⟨e, List.Mem.tail _ he, hpe⟩

theorem mapEdges_nodup {n1 : Nat} (hn1 : 2 ≤ n1) {es : List Edge}
    (hnd : NoDupEdges es) : NoDupEdges (mapEdges n1 es) := by
  induction es with
  | nil => exact trivial
  | cons hd tl ih =>
      rcases hd with ⟨u, v⟩
      rcases hnd with ⟨hnot, htl⟩
      refine ⟨?_, ih htl⟩
      intro hm
      rcases of_mem_mapEdges hm with ⟨e, he, hpe⟩
      injection hpe with h1 h2
      have hu : u = e.1 := shiftV_inj hn1 h1
      have hv : v = e.2 := shiftV_inj hn1 h2
      have : (u, v) = e := by cases e; subst hu; subst hv; rfl
      subst this
      exact hnot he

theorem noDup_append {L1 L2 : List Edge} (h1 : NoDupEdges L1) (h2 : NoDupEdges L2)
    (hdisj : ∀ e, e ∈ L1 → e ∉ L2) : NoDupEdges (L1 ++ L2) := by
  induction L1 with
  | nil => exact h2
  | cons hd tl ih =>
      rcases h1 with ⟨hnot, htl⟩
      refine ⟨?_, ih htl (fun e he => hdisj e (List.Mem.tail _ he))⟩
      intro hm
      rcases List.mem_append.mp hm with hm1 | hm2
      · exact hnot hm1
      · exact hdisj hd (List.Mem.head _) hm2

theorem mapEdges_length (n1 : Nat) (es : List Edge) :
    (mapEdges n1 es).length = es.length := by
  induction es with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨u, v⟩; simp [mapEdges, ih]

theorem eraseIdx_append_left {α : Type} (L1 L2 : List α) {k : Nat} (hk : k < L1.length) :
    eraseIdx (L1 ++ L2) k = eraseIdx L1 k ++ L2 := by
  induction L1 generalizing k with
  | nil => cases hk
  | cons x xs ih =>
      cases k with
      | zero => rfl
      | succ j => simp only [List.length_cons] at hk; simp [eraseIdx, @ih j (by omega)]

theorem eraseIdx_append_right {α : Type} (L1 L2 : List α) (r : Nat) :
    eraseIdx (L1 ++ L2) (L1.length + r) = L1 ++ eraseIdx L2 r := by
  induction L1 with
  | nil => simp
  | cons x xs ih =>
      have h : (x :: xs).length + r = (xs.length + r) + 1 := by simp; omega
      rw [h]; simp [eraseIdx, ih]

theorem mapEdges_eraseIdx (n1 : Nat) (es : List Edge) (r : Nat) :
    eraseIdx (mapEdges n1 es) r = mapEdges n1 (eraseIdx es r) := by
  induction es generalizing r with
  | nil => simp [mapEdges, eraseIdx]
  | cons hd tl ih =>
      rcases hd with ⟨u, v⟩
      cases r with
      | zero => rfl
      | succ j => simp [mapEdges, eraseIdx, ih]

theorem forced_same_color_of_not_has3Col {e0 : Edge} {rest : List Edge}
    (hnot : ¬ Has3Col (e0 :: rest)) {c : Nat → Col3} (hc : Valid3Col rest c) :
    c e0.1 = c e0.2 := by
  cases heq : eqCol (c e0.1) (c e0.2) with
  | true => exact eqCol_sound heq
  | false =>
      exfalso
      apply hnot
      refine ⟨c, ?_⟩
      intro e he
      cases he with
      | head =>
          intro hsame
          rw [hsame] at heq
          cases hc2 : c e0.2 <;> rw [hc2] at heq <;> cases heq
      | tail _ ht => exact hc e ht

theorem degOf_append (L1 L2 : List Edge) (w : Nat) :
    degOf (L1 ++ L2) w = degOf L1 w + degOf L2 w := by
  induction L1 with
  | nil => simp [degOf]
  | cons hd tl ih => simp [degOf, ih, Nat.add_assoc]

theorem degOf_zero_of_lt {es : List Edge} {n1 w : Nat}
    (hb : ∀ e, e ∈ es → e.1 < e.2 ∧ e.2 < n1) (hw : n1 ≤ w) : degOf es w = 0 := by
  induction es with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨u, v⟩
      have hhd : u < v ∧ v < n1 := hb (u, v) (List.Mem.head _)
      have ih_tl := ih (fun e he => hb e (List.Mem.tail _ he))
      simp only [degOf, incEdge, show u ≠ w by omega, show v ≠ w by omega, ite_false, ih_tl]

theorem degOf_mapEdges_zero {n1 n2 : Nat} (hn1 : 1 ≤ n1) {es : List Edge}
    (hb : ∀ e, e ∈ es → e.1 < e.2 ∧ e.2 < n2) : degOf (mapEdges n1 es) 0 = degOf es 0 := by
  induction es with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨u, v⟩
      have huv : u < v ∧ v < n2 := hb (u, v) (List.Mem.head _)
      have ih_tl := ih (fun e he => hb e (List.Mem.tail _ he))
      simp only [mapEdges, degOf, incEdge, shiftV, show v ≠ 0 by omega,
        show n1 + v - 1 ≠ 0 by omega, ite_false, ih_tl]
      by_cases hu : u = 0
      · subst hu; simp
      · simp [hu, show n1 + u - 1 ≠ 0 by omega]

theorem degOf_mapEdges_mid {n1 n2 w : Nat} (hw1 : 1 ≤ w) (hw2 : w < n1) {es : List Edge}
    (hb : ∀ e, e ∈ es → e.1 < e.2 ∧ e.2 < n2) : degOf (mapEdges n1 es) w = 0 := by
  induction es with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨u, v⟩
      have huv : u < v ∧ v < n2 := hb (u, v) (List.Mem.head _)
      have ih_tl := ih (fun e he => hb e (List.Mem.tail _ he))
      simp only [mapEdges, degOf, incEdge, shiftV, show v ≠ 0 by omega,
        show n1 + v - 1 ≠ w by omega, ite_false, ih_tl]
      by_cases hu : u = 0
      · subst hu; simp [show 0 ≠ w by omega]
      · simp [hu, show n1 + u - 1 ≠ w by omega]

theorem degOf_mapEdges_high {n1 n2 v : Nat} (hn1 : 1 ≤ n1) (hv1 : 1 ≤ v) {es : List Edge}
    (hb : ∀ e, e ∈ es → e.1 < e.2 ∧ e.2 < n2) :
    degOf (mapEdges n1 es) (n1 + v - 1) = degOf es v := by
  induction es with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      have hab : a < b ∧ b < n2 := hb (a, b) (List.Mem.head _)
      have ih_tl := ih (fun e he => hb e (List.Mem.tail _ he))
      simp only [mapEdges, degOf, incEdge, shiftV, show b ≠ 0 by omega, ite_false, ih_tl]
      have hb_iff : (n1 + b - 1 = n1 + v - 1) ↔ (b = v) := by omega
      by_cases ha : a = 0
      · subst ha; simp [show 0 ≠ n1 + v - 1 by omega, show 0 ≠ v by omega, hb_iff]
      · have ha_iff : (n1 + a - 1 = n1 + v - 1) ↔ (a = v) := by omega
        simp [ha, ha_iff, hb_iff]

theorem mem_of_mem_eraseIdx {α : Type} {e : α} {L : List α} {j : Nat}
    (h : e ∈ eraseIdx L j) : e ∈ L := by
  induction L generalizing j with
  | nil => cases h
  | cons x xs ih =>
      cases j with
      | zero => exact List.Mem.tail _ h
      | succ m =>
          cases h with
          | head => exact List.Mem.head _
          | tail _ ht => exact List.Mem.tail _ (ih ht)

/-- Universal Hajos-join theorem on raw edge list `bridge :: (G1.rest ++ mapEdges G1.n G2.rest)`. -/
theorem hajosRaw_properties (G1 G2 : Good4CritGraph) :
    (∀ e, e ∈ ((G1.y0, shiftV G1.n G2.y0) :: (G1.rest ++ mapEdges G1.n G2.rest)) →
      e.1 < e.2 ∧ e.2 < G1.n + G2.n - 1) ∧
    NoDupEdges ((G1.y0, shiftV G1.n G2.y0) :: (G1.rest ++ mapEdges G1.n G2.rest)) ∧
    IsEdge4Critical ((G1.y0, shiftV G1.n G2.y0) :: (G1.rest ++ mapEdges G1.n G2.rest)) ∧
    (∀ w, w < G1.n + G2.n - 1 →
      4 ≤ degOf ((G1.y0, shiftV G1.n G2.y0) :: (G1.rest ++ mapEdges G1.n G2.rest)) w) := by
  have hn1 : 2 ≤ G1.n := by have := G1.h_y0_pos; have := G1.h_y0_lt; omega
  have hn2 : 2 ≤ G2.n := by have := G2.h_y0_pos; have := G2.h_y0_lt; omega
  have hy1_pos := G1.h_y0_pos
  have hy1_lt := G1.h_y0_lt
  have hy2_pos := G2.h_y0_pos
  have hy2_lt := G2.h_y0_lt
  have hsy2 : shiftV G1.n G2.y0 = G1.n + G2.y0 - 1 := by
    simp [shiftV, show G2.y0 ≠ 0 by omega]
  -- 1. Bounds
  have hbounds : ∀ e, e ∈ ((G1.y0, shiftV G1.n G2.y0) :: (G1.rest ++ mapEdges G1.n G2.rest)) →
      e.1 < e.2 ∧ e.2 < G1.n + G2.n - 1 := by
    intro e he
    cases he with
    | head => simp only [hsy2]; exact ⟨by omega, by omega⟩
    | tail _ het =>
        rcases List.mem_append.mp het with h1 | h2
        · have hb1 := G1.h_rest_bounds e h1
          exact ⟨hb1.1, by omega⟩
        · rcases of_mem_mapEdges h2 with ⟨e2, he2, rfl⟩
          rcases e2 with ⟨u, v⟩
          have hb2 : u < v ∧ v < G2.n := G2.h_rest_bounds (u, v) he2
          simp only [shiftV, show v ≠ 0 by omega, ite_false]
          by_cases hu : u = 0
          · subst hu; simp; omega
          · simp [hu]; omega
  -- 2. NoDupEdges
  have hnodup : NoDupEdges ((G1.y0, shiftV G1.n G2.y0) :: (G1.rest ++ mapEdges G1.n G2.rest)) := by
    refine ⟨?_, noDup_append G1.h_nodup.2 (mapEdges_nodup hn1 G2.h_nodup.2) ?_⟩
    · intro hm
      rcases List.mem_append.mp hm with hm1 | hm2
      · have hb1 := G1.h_rest_bounds _ hm1
        simp only [hsy2] at hb1; omega
      · rcases of_mem_mapEdges hm2 with ⟨e2, he2, hpe⟩
        rcases e2 with ⟨u, v⟩
        have hb2 : u < v ∧ v < G2.n := G2.h_rest_bounds (u, v) he2
        injection hpe with hp1 hp2
        simp only [shiftV] at hp1
        simp only [shiftV, show v ≠ 0 by omega, ite_false] at hp2
        by_cases hu : u = 0
        · subst hu; simp at hp1; omega
        · simp [hu] at hp1; omega
    · intro e he1 he2
      rcases e with ⟨a, b⟩
      have hb1 : a < b ∧ b < G1.n := G1.h_rest_bounds (a, b) he1
      rcases of_mem_mapEdges he2 with ⟨e2, he2m, hpe⟩
      rcases e2 with ⟨u, v⟩
      have hb2 : u < v ∧ v < G2.n := G2.h_rest_bounds (u, v) he2m
      injection hpe with _ hp2
      simp only [shiftV, show v ≠ 0 by omega, ite_false] at hp2
      omega
  -- 3. Edge-4-Criticality
  have hnot3 : ¬ Has3Col ((G1.y0, shiftV G1.n G2.y0) :: (G1.rest ++ mapEdges G1.n G2.rest)) := by
    intro hhas; rcases hhas with ⟨c, hc⟩
    have hc1 : Valid3Col G1.rest c :=
      fun e he => hc e (List.Mem.tail _ (List.mem_append_left _ he))
    have heq1 : c 0 = c G1.y0 := forced_same_color_of_not_has3Col G1.h_crit.1 hc1
    let c2 : Nat → Col3 := fun v => c (shiftV G1.n v)
    have hc2 : Valid3Col G2.rest c2 :=
      fun e he => hc (shiftV G1.n e.1, shiftV G1.n e.2)
        (List.Mem.tail _ (List.mem_append_right _ (mem_mapEdges_of_mem G1.n he)))
    have heq2 : c2 0 = c2 G2.y0 := forced_same_color_of_not_has3Col G2.h_crit.1 hc2
    have hc2_0 : c2 0 = c 0 := rfl
    exact hc (G1.y0, shiftV G1.n G2.y0) (List.Mem.head _) (heq1.symm.trans (hc2_0.symm.trans heq2))
  have hdel : ∀ k, k < ((G1.y0, shiftV G1.n G2.y0) :: (G1.rest ++ mapEdges G1.n G2.rest)).length →
      Has3Col (eraseIdx ((G1.y0, shiftV G1.n G2.y0) :: (G1.rest ++ mapEdges G1.n G2.rest)) k) := by
    intro k hk
    cases k with
    | zero =>
        simp only [eraseIdx]
        rcases G1.h_crit.2 0 (by simp) with ⟨c1, hc1⟩
        rcases G2.h_crit.2 0 (by simp) with ⟨c2, hc2⟩
        simp only [eraseIdx] at hc1 hc2
        let c2' : Nat → Col3 := fun v => swapCol (c1 0) (c2 0) (c2 v)
        refine ⟨glueCol G1.n c1 c2', ?_⟩
        intro e he
        rcases List.mem_append.mp he with he1 | he2
        · have hb1 := G1.h_rest_bounds e he1
          rw [glueCol_lt (by omega), glueCol_lt hb1.2]
          exact hc1 e he1
        · rcases of_mem_mapEdges he2 with ⟨e2, he2m, rfl⟩
          rw [glueCol_shiftV (by omega) (swapCol_self _ _), glueCol_shiftV (by omega) (swapCol_self _ _)]
          exact swapCol_inj (hc2 e2 he2m)
    | succ j =>
        simp only [List.length_cons, List.length_append, mapEdges_length] at hk
        by_cases hj : j < G1.rest.length
        · simp only [eraseIdx, eraseIdx_append_left G1.rest _ hj]
          rcases G1.h_crit.2 (j + 1) (by simp; omega) with ⟨c1, hc1⟩
          rcases G2.h_crit.2 0 (by simp) with ⟨c2, hc2⟩
          simp only [eraseIdx] at hc1 hc2
          have hc1_head : c1 0 ≠ c1 G1.y0 := hc1 (0, G1.y0) (List.Mem.head _)
          have hc2_same : c2 0 = c2 G2.y0 := forced_same_color_of_not_has3Col G2.h_crit.1 hc2
          let c2' : Nat → Col3 := fun v => swapCol (c1 0) (c2 0) (c2 v)
          refine ⟨glueCol G1.n c1 c2', ?_⟩
          intro e he
          cases he with
          | head =>
              rw [glueCol_lt G1.h_y0_lt, glueCol_shiftV (by omega) (swapCol_self _ _)]
              have hc2'_y2 : c2' G2.y0 = c1 0 := by
                show swapCol (c1 0) (c2 0) (c2 G2.y0) = c1 0
                rw [← hc2_same]; exact swapCol_self _ _
              rw [hc2'_y2]
              exact Ne.symm hc1_head
          | tail _ het =>
              rcases List.mem_append.mp het with he1 | he2
              · have hb1 := G1.h_rest_bounds e (mem_of_mem_eraseIdx he1)
                rw [glueCol_lt (by omega), glueCol_lt hb1.2]
                exact hc1 e (List.Mem.tail _ he1)
              · rcases of_mem_mapEdges he2 with ⟨e2, he2m, rfl⟩
                rw [glueCol_shiftV (by omega) (swapCol_self _ _), glueCol_shiftV (by omega) (swapCol_self _ _)]
                exact swapCol_inj (hc2 e2 he2m)
        · let r := j - G1.rest.length
          have hj_eq : j = G1.rest.length + r := by omega
          have hr_lt : r < G2.rest.length := by omega
          simp only [eraseIdx, hj_eq, eraseIdx_append_right, mapEdges_eraseIdx]
          rcases G1.h_crit.2 0 (by simp) with ⟨c1, hc1⟩
          rcases G2.h_crit.2 (r + 1) (by simp; omega) with ⟨c2, hc2⟩
          simp only [eraseIdx] at hc1 hc2
          have hc1_same : c1 0 = c1 G1.y0 := forced_same_color_of_not_has3Col G1.h_crit.1 hc1
          have hc2_head : c2 0 ≠ c2 G2.y0 := hc2 (0, G2.y0) (List.Mem.head _)
          let c2' : Nat → Col3 := fun v => swapCol (c1 0) (c2 0) (c2 v)
          refine ⟨glueCol G1.n c1 c2', ?_⟩
          intro e he
          cases he with
          | head =>
              rw [glueCol_lt G1.h_y0_lt, glueCol_shiftV (by omega) (swapCol_self _ _)]
              have hc2'_0 : c2' 0 = c1 0 := swapCol_self _ _
              have hc2'_ne : c2' 0 ≠ c2' G2.y0 := swapCol_inj hc2_head
              rw [← hc1_same, ← hc2'_0]
              exact hc2'_ne
          | tail _ het =>
              rcases List.mem_append.mp het with he1 | he2
              · have hb1 := G1.h_rest_bounds e he1
                rw [glueCol_lt (by omega), glueCol_lt hb1.2]
                exact hc1 e he1
              · rcases of_mem_mapEdges he2 with ⟨e2, he2m, rfl⟩
                rw [glueCol_shiftV (by omega) (swapCol_self _ _), glueCol_shiftV (by omega) (swapCol_self _ _)]
                exact swapCol_inj (hc2 e2 (List.Mem.tail _ he2m))
  -- 4. Minimum degree >= 4
  have hmindeg : ∀ w, w < G1.n + G2.n - 1 →
      4 ≤ degOf ((G1.y0, shiftV G1.n G2.y0) :: (G1.rest ++ mapEdges G1.n G2.rest)) w := by
    intro w hw
    simp only [degOf, degOf_append, incEdge]
    by_cases hw0 : w = 0
    · subst hw0
      have hd1 := G1.h_mindeg 0 (by omega)
      have hd2 := G2.h_mindeg 0 (by omega)
      simp only [degOf, incEdge, ite_true, show G1.y0 ≠ 0 by omega,
        show G2.y0 ≠ 0 by omega, ite_false] at hd1 hd2
      rw [degOf_mapEdges_zero (by omega) G2.h_rest_bounds, hsy2]
      simp only [show G1.y0 ≠ 0 by omega, show G1.n + G2.y0 - 1 ≠ 0 by omega, ite_false]
      omega
    · by_cases hw_lt1 : w < G1.n
      · have hd1 := G1.h_mindeg w hw_lt1
        simp only [degOf, incEdge, show 0 ≠ w by omega, ite_false] at hd1
        rw [degOf_mapEdges_mid (by omega) hw_lt1 G2.h_rest_bounds, hsy2]
        simp only [show G1.n + G2.y0 - 1 ≠ w by omega, ite_false]
        by_cases hy1w : G1.y0 = w
        · subst hy1w; simp only [ite_true] at hd1 ⊢; omega
        · simp only [hy1w, ite_false] at hd1 ⊢; omega
      · let v := w - G1.n + 1
        have hv1 : 1 ≤ v := by omega
        have hv_lt2 : v < G2.n := by omega
        have hw_eq : w = G1.n + v - 1 := by omega
        have hd2 := G2.h_mindeg v hv_lt2
        simp only [degOf, incEdge, show 0 ≠ v by omega, ite_false] at hd2
        rw [degOf_zero_of_lt G1.h_rest_bounds (by omega), hw_eq,
            degOf_mapEdges_high (by omega) hv1 G2.h_rest_bounds, hsy2]
        simp only [show G1.y0 ≠ G1.n + v - 1 by omega, ite_false]
        have hiff : (G1.n + G2.y0 - 1 = G1.n + v - 1) ↔ (G2.y0 = v) := by omega
        by_cases hy2v : G2.y0 = v
        · simp only [hy2v, ite_true] at hd2 ⊢; omega
        · simp only [hy2v, hiff, ite_false] at hd2 ⊢; omega
  exact ⟨hbounds, hnodup, ⟨hnot3, hdel⟩, hmindeg⟩

/-- Swapping the first two edges `eA :: (0, z) :: L` into `(0, z) :: eA :: L` yields `Good4CritGraph`. -/
theorem valid3Col_swap2 {eA eB : Edge} {L : List Edge} {c : Nat → Col3}
    (hc : Valid3Col (eA :: eB :: L) c) : Valid3Col (eB :: eA :: L) c := by
  intro e he
  cases he with
  | head => exact hc eB (List.Mem.tail _ (List.Mem.head _))
  | tail _ ht =>
      cases ht with
      | head => exact hc eA (List.Mem.head _)
      | tail _ htt => exact hc e (List.Mem.tail _ (List.Mem.tail _ htt))

def swapHead2Good (n z : Nat) (eA : Edge) (L : List Edge)
    (hb : ∀ e, e ∈ (eA :: (0, z) :: L) → e.1 < e.2 ∧ e.2 < n)
    (hnd : NoDupEdges (eA :: (0, z) :: L))
    (hcrit : IsEdge4Critical (eA :: (0, z) :: L))
    (hmindeg : ∀ w, w < n → 4 ≤ degOf (eA :: (0, z) :: L) w) : Good4CritGraph := by
  have hz := hb (0, z) (List.Mem.tail _ (List.Mem.head _))
  refine {
    n := n
    y0 := z
    rest := eA :: L
    h_y0_pos := hz.1
    h_y0_lt := hz.2
    h_rest_bounds := fun e he => by
      cases he with
      | head => exact hb eA (List.Mem.head _)
      | tail _ ht => exact hb e (List.Mem.tail _ (List.Mem.tail _ ht))
    h_nodup := by
      rcases hnd with ⟨hnotA, hnotZ, hndL⟩
      refine ⟨?_, ⟨?_, hndL⟩⟩
      · intro hm
        cases hm with
        | head => exact hnotA (List.Mem.head _)
        | tail _ ht => exact hnotZ ht
      · intro hm; exact hnotA (List.Mem.tail _ hm)
    h_crit := ⟨fun hhas => match hhas with | ⟨c, hc⟩ => hcrit.1 ⟨c, valid3Col_swap2 hc⟩, fun i hi => by
      cases i with
      | zero => exact hcrit.2 1 (by simp)
      | succ k =>
          cases k with
          | zero => exact hcrit.2 0 (by simp)
          | succ m =>
              simp only [List.length_cons] at hi
              rcases hcrit.2 (m + 2) (by simp; omega) with ⟨c, hc⟩
              exact ⟨c, valid3Col_swap2 hc⟩⟩
    h_mindeg := fun w hw => by
      have hd := hmindeg w hw
      simp only [degOf] at hd ⊢
      exact Nat.le_trans hd (by omega)
  }

/-- Vertex deletion is 3-colorable whenever minimum degree >= 1 and graph is edge-4-critical. -/
theorem deleteVertex_has3Col_of_edgeCrit {es : List Edge}
    (hcrit : IsEdge4Critical es) {w : Nat} (hd : 1 ≤ degOf es w) :
    Has3Col (deleteVertexEdges es w) := by
  have hex : ∃ idx, idx < es.length ∧ ∀ e, e ∈ deleteVertexEdges es w → e ∈ eraseIdx es idx := by
    clear hcrit
    induction es with
    | nil => simp [degOf] at hd
    | cons hd_e tl ih =>
        by_cases hinc : (hd_e.1 == w || hd_e.2 == w) = true
        · refine ⟨0, by simp, ?_⟩
          intro e he
          simp only [deleteVertexEdges, List.mem_filter, Bool.not_eq_true'] at he
          cases he.1 with
          | head => rw [hinc] at he; cases he.2
          | tail _ ht => exact ht
        · have hinc_f : (hd_e.1 == w || hd_e.2 == w) = false := Bool.eq_false_iff.mpr hinc
          have h1 : hd_e.1 ≠ w := fun h => by subst h; simp at hinc_f
          have h2 : hd_e.2 ≠ w := fun h => by subst h; simp at hinc_f
          simp only [degOf, incEdge, h1, h2, ite_false] at hd
          rcases ih (by omega) with ⟨idx, hidx, hsub⟩
          refine ⟨idx + 1, by simp; omega, ?_⟩
          intro e he
          simp only [deleteVertexEdges, List.mem_filter] at he
          cases he.1 with
          | head => exact List.Mem.head _
          | tail _ ht =>
              exact List.Mem.tail _ (hsub e (List.mem_filter.mpr ⟨ht, he.2⟩))
  rcases hex with ⟨idx, hidx, hsub⟩
  rcases hcrit.2 idx hidx with ⟨c, hc⟩
  exact ⟨c, fun e he => hc e (hsub e he)⟩

/-! ## Section 4: 11-Seed Basis Semigroup Closure for ALL n >= 12 -/

structure SeedBasis12To22 where
  s12 : Good4CritGraph
  z12 : Nat
  tail12 : List Edge
  hs12_n : s12.n = 12
  hs12_rest : s12.rest = (0, z12) :: tail12
  s13 : Good4CritGraph
  hs13_n : s13.n = 13
  s14 : Good4CritGraph
  hs14_n : s14.n = 14
  s15 : Good4CritGraph
  hs15_n : s15.n = 15
  s16 : Good4CritGraph
  hs16_n : s16.n = 16
  s17 : Good4CritGraph
  hs17_n : s17.n = 17
  s18 : Good4CritGraph
  hs18_n : s18.n = 18
  s19 : Good4CritGraph
  hs19_n : s19.n = 19
  s20 : Good4CritGraph
  hs20_n : s20.n = 20
  s21 : Good4CritGraph
  hs21_n : s21.n = 21
  s22 : Good4CritGraph
  hs22_n : s22.n = 22

theorem swapHead2_spec {n z : Nat} {eA : Edge} {L : List Edge}
    (h : (∀ e, e ∈ (eA :: (0, z) :: L) → e.1 < e.2 ∧ e.2 < n) ∧
         NoDupEdges (eA :: (0, z) :: L) ∧
         IsEdge4Critical (eA :: (0, z) :: L) ∧
         (∀ w, w < n → 4 ≤ degOf (eA :: (0, z) :: L) w)) :
    0 < z ∧ z < n ∧
    (∀ e, e ∈ (eA :: L) → e.1 < e.2 ∧ e.2 < n) ∧
    NoDupEdges ((0, z) :: eA :: L) ∧
    IsEdge4Critical ((0, z) :: eA :: L) ∧
    (∀ w, w < n → 4 ≤ degOf ((0, z) :: eA :: L) w) := by
  let g := swapHead2Good n z eA L h.1 h.2.1 h.2.2.1 h.2.2.2
  exact ⟨g.h_y0_pos, g.h_y0_lt, g.h_rest_bounds, g.h_nodup, g.h_crit, g.h_mindeg⟩

def joinWithS12 (B : SeedBasis12To22) (G2 : Good4CritGraph) : Good4CritGraph :=
  have hraw : (∀ e, e ∈ ((B.s12.y0, shiftV B.s12.n G2.y0) :: ((0, B.z12) :: (B.tail12 ++ mapEdges B.s12.n G2.rest))) →
        e.1 < e.2 ∧ e.2 < B.s12.n + G2.n - 1) ∧
      NoDupEdges ((B.s12.y0, shiftV B.s12.n G2.y0) :: ((0, B.z12) :: (B.tail12 ++ mapEdges B.s12.n G2.rest))) ∧
      IsEdge4Critical ((B.s12.y0, shiftV B.s12.n G2.y0) :: ((0, B.z12) :: (B.tail12 ++ mapEdges B.s12.n G2.rest))) ∧
      (∀ w, w < B.s12.n + G2.n - 1 →
        4 ≤ degOf ((B.s12.y0, shiftV B.s12.n G2.y0) :: ((0, B.z12) :: (B.tail12 ++ mapEdges B.s12.n G2.rest))) w) := by
    have h0 := hajosRaw_properties B.s12 G2
    rw [B.hs12_rest, List.cons_append] at h0
    exact h0
  let hs := swapHead2_spec hraw
  {
    n := B.s12.n + G2.n - 1
    y0 := B.z12
    rest := (B.s12.y0, shiftV B.s12.n G2.y0) :: (B.tail12 ++ mapEdges B.s12.n G2.rest)
    h_y0_pos := hs.1
    h_y0_lt := hs.2.1
    h_rest_bounds := hs.2.2.1
    h_nodup := hs.2.2.2.1
    h_crit := hs.2.2.2.2.1
    h_mindeg := hs.2.2.2.2.2
  }

theorem joinWithS12_n (B : SeedBasis12To22) (G2 : Good4CritGraph) :
    (joinWithS12 B G2).n = G2.n + 11 := by
  have := B.hs12_n
  have : 2 ≤ G2.n := by have := G2.h_y0_pos; have := G2.h_y0_lt; omega
  show B.s12.n + G2.n - 1 = G2.n + 11
  omega

def pickSeed (B : SeedBasis12To22) : Nat → Good4CritGraph
  | 0 => B.s12 | 1 => B.s13 | 2 => B.s14 | 3 => B.s15 | 4 => B.s16 | 5 => B.s17
  | 6 => B.s18 | 7 => B.s19 | 8 => B.s20 | 9 => B.s21 | _ => B.s22

theorem pickSeed_n (B : SeedBasis12To22) {r : Nat} (hr : r < 11) :
    (pickSeed B r).n = 12 + r := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact B.hs12_n
  · exact B.hs13_n
  · exact B.hs14_n
  · exact B.hs15_n
  · exact B.hs16_n
  · exact B.hs17_n
  · exact B.hs18_n
  · exact B.hs19_n
  · exact B.hs20_n
  · exact B.hs21_n
  · exact B.hs22_n

def iterJoinS12 (B : SeedBasis12To22) : Nat → Good4CritGraph → Good4CritGraph
  | 0, G => G
  | q + 1, G => joinWithS12 B (iterJoinS12 B q G)

theorem iterJoinS12_n (B : SeedBasis12To22) (q : Nat) (G : Good4CritGraph) :
    (iterJoinS12 B q G).n = G.n + 11 * q := by
  induction q with
  | zero => simp [iterJoinS12]
  | succ k ih =>
      simp only [iterJoinS12, joinWithS12_n, ih]
      omega

def buildGraphGe12 (B : SeedBasis12To22) (n : Nat) : Good4CritGraph :=
  iterJoinS12 B ((n - 12) / 11) (pickSeed B ((n - 12) % 11))

theorem buildGraphGe12_all_orders (B : SeedBasis12To22) (n : Nat) (hn : 12 ≤ n) :
    let G := buildGraphGe12 B n
    G.n = n ∧
    NoDupEdges G.edges ∧
    (∀ e, e ∈ G.edges → e.1 < e.2 ∧ e.2 < n) ∧
    IsEdge4Critical G.edges ∧
    (∀ w, w < n → Has3Col (deleteVertexEdges G.edges w)) ∧
    (∀ w, w < n → 4 ≤ degOf G.edges w) := by
  let G := buildGraphGe12 B n
  have hGn : G.n = n := by
    show (iterJoinS12 B ((n - 12) / 11) (pickSeed B ((n - 12) % 11))).n = n
    rw [iterJoinS12_n, pickSeed_n B (Nat.mod_lt _ (by omega))]
    omega
  refine ⟨hGn, G.h_nodup, ?_, G.h_crit, ?_, ?_⟩
  · intro e he
    rw [← hGn]
    cases he with
    | head => exact ⟨G.h_y0_pos, G.h_y0_lt⟩
    | tail _ ht => exact G.h_rest_bounds e ht
  · intro w hw
    have hd := G.h_mindeg w (by omega)
    exact deleteVertex_has3Col_of_edgeCrit G.h_crit (by omega)
  · intro w hw
    exact G.h_mindeg w (by omega)


/-! ## Section 5: Kernel-Certified 4-Regular 4-Critical Seeds (n = 12..22) -/

def K0 : List Bool := [false,false,false,false,false,false]
def K1 : List Bool := [false,false,false,false,false,true]
def K2 : List Bool := [false,false,false,false,true,false]
def K3 : List Bool := [false,false,false,false,true,true]
def K4 : List Bool := [false,false,false,true,false,false]
def K5 : List Bool := [false,false,false,true,false,true]
def K6 : List Bool := [false,false,false,true,true,false]
def K7 : List Bool := [false,false,false,true,true,true]
def K8 : List Bool := [false,false,true,false,false,false]
def K9 : List Bool := [false,false,true,false,false,true]
def K10 : List Bool := [false,false,true,false,true,false]
def K11 : List Bool := [false,false,true,false,true,true]
def K12 : List Bool := [false,false,true,true,false,false]
def K13 : List Bool := [false,false,true,true,false,true]
def K14 : List Bool := [false,false,true,true,true,false]
def K15 : List Bool := [false,false,true,true,true,true]
def K16 : List Bool := [false,true,false,false,false,false]
def K17 : List Bool := [false,true,false,false,false,true]
def K18 : List Bool := [false,true,false,false,true,false]
def K19 : List Bool := [false,true,false,false,true,true]
def K20 : List Bool := [false,true,false,true,false,false]
def K21 : List Bool := [false,true,false,true,false,true]
def K22 : List Bool := [false,true,false,true,true,false]
def K23 : List Bool := [false,true,false,true,true,true]
def K24 : List Bool := [false,true,true,false,false,false]
def K25 : List Bool := [false,true,true,false,false,true]
def K26 : List Bool := [false,true,true,false,true,false]
def K27 : List Bool := [false,true,true,false,true,true]
def K28 : List Bool := [false,true,true,true,false,false]
def K29 : List Bool := [false,true,true,true,false,true]
def K30 : List Bool := [false,true,true,true,true,false]
def K31 : List Bool := [false,true,true,true,true,true]
def K32 : List Bool := [true,false,false,false,false,false]
def K33 : List Bool := [true,false,false,false,false,true]
def K34 : List Bool := [true,false,false,false,true,false]
def K35 : List Bool := [true,false,false,false,true,true]
def K36 : List Bool := [true,false,false,true,false,false]
def K37 : List Bool := [true,false,false,true,false,true]
def K38 : List Bool := [true,false,false,true,true,false]
def K39 : List Bool := [true,false,false,true,true,true]
def K40 : List Bool := [true,false,true,false,false,false]
def K41 : List Bool := [true,false,true,false,false,true]
def K42 : List Bool := [true,false,true,false,true,false]
def K43 : List Bool := [true,false,true,false,true,true]
def K44 : List Bool := [true,false,true,true,false,false]
def K45 : List Bool := [true,false,true,true,false,true]
def K46 : List Bool := [true,false,true,true,true,false]
def K47 : List Bool := [true,false,true,true,true,true]
def K48 : List Bool := [true,true,false,false,false,false]
def K49 : List Bool := [true,true,false,false,false,true]
def K50 : List Bool := [true,true,false,false,true,false]
def K51 : List Bool := [true,true,false,false,true,true]
def K52 : List Bool := [true,true,false,true,false,false]
def K53 : List Bool := [true,true,false,true,false,true]
def K54 : List Bool := [true,true,false,true,true,false]
def K55 : List Bool := [true,true,false,true,true,true]
def K56 : List Bool := [true,true,true,false,false,false]
def K57 : List Bool := [true,true,true,false,false,true]
def K58 : List Bool := [true,true,true,false,true,false]
def K59 : List Bool := [true,true,true,false,true,true]
def K60 : List Bool := [true,true,true,true,false,false]
def K61 : List Bool := [true,true,true,true,false,true]
def K62 : List Bool := [true,true,true,true,true,false]
def K63 : List Bool := [true,true,true,true,true,true]
def seed12Tail : List Edge := [(0, 8), (0, 9), (1, 2), (1, 3), (1, 7), (1, 10), (2, 4), (2, 5), (2, 9), (3, 4), (3, 7), (3, 11), (4, 8), (4, 9), (5, 8), (5, 11), (6, 7), (6, 10), (6, 11), (7, 9), (8, 10), (10, 11)]
def seed12Rest : List Edge := (0, 6) :: seed12Tail
def seed12EsB : List (List Bool × List Bool) := [(B0,B5),(B0,B6),(B0,B8),(B0,B9),(B1,B2),(B1,B3),(B1,B7),(B1,B10),(B2,B4),(B2,B5),(B2,B9),(B3,B4),(B3,B7),(B3,B11),(B4,B8),(B4,B9),(B5,B8),(B5,B11),(B6,B7),(B6,B10),(B6,B11),(B7,B9),(B8,B10),(B10,B11)]
def seed12ET : BTrie (Option (List Bool × List Bool)) := .node (.node (.node (.node (.node (.node (.leaf (some (B0, B5))) (.leaf (some (B0, B6)))) (.node (.leaf (some (B0, B8))) (.leaf (some (B0, B9))))) (.node (.node (.leaf (some (B1, B2))) (.leaf (some (B1, B3)))) (.node (.leaf (some (B1, B7))) (.leaf (some (B1, B10)))))) (.node (.node (.node (.leaf (some (B2, B4))) (.leaf (some (B2, B5)))) (.node (.leaf (some (B2, B9))) (.leaf (some (B3, B4))))) (.node (.node (.leaf (some (B3, B7))) (.leaf (some (B3, B11)))) (.node (.leaf (some (B4, B8))) (.leaf (some (B4, B9))))))) (.node (.node (.node (.node (.leaf (some (B5, B8))) (.leaf (some (B5, B11)))) (.node (.leaf (some (B6, B7))) (.leaf (some (B6, B10))))) (.node (.node (.leaf (some (B6, B11))) (.leaf (some (B7, B9)))) (.node (.leaf (some (B8, B10))) (.leaf (some (B10, B11)))))) (.leaf (none)))) (.leaf (none))
def seed12 : Good4CritGraph :=
  mkGoodSeed 12 5 B5 seed12Rest seed12EsB seed12ET
    (.U B8 K2 K16 .c2 (.S B2 (.U B4 K8 K14 .c1 (.U B9 K3 K15 .c2 (.S B1 (.C K4) (.U B7 K6 K21 .c0 (.U B3 K12 K5 .c2 (.U B10 K7 K22 .c0 (.U B11 K23 K17 .c2 (.C K13))))) (.U B3 K11 K5 .c0 (.U B7 K12 K6 .c1 (.U B6 K1 K18 .c2 (.U B11 K13 K17 .c2 (.C K20)))))))) (.C K9) (.U B9 K3 K10 .c1 (.U B4 K15 K8 .c0 (.S B1 (.U B7 K6 K21 .c2 (.U B3 K5 K12 .c1 (.U B6 K1 K18 .c1 (.U B10 K7 K19 .c2 (.C K22))))) (.U B3 K11 K5 .c2 (.U B7 K6 K12 .c0 (.U B10 K7 K22 .c0 (.U B11 K23 K17 .c2 (.C K13))))) (.C K4))))))
    [.node (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c1)) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c1)) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c2))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)) (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c2))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c2))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)) (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c2))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0)) (.leaf .c1)) (.node (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c2))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0)) (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c2))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)) (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c2))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem seed12_is_4regular : ∀ v, v < 12 → degOf seed12.edges v = 4 :=
  checkExactReg4_sound 12 rfl

def seed13Rest : List Edge := [(0, 5), (0, 8), (0, 12), (1, 2), (1, 6), (1, 9), (2, 3), (2, 7), (2, 10), (3, 4), (3, 8), (3, 11), (4, 5), (4, 9), (4, 12), (5, 6), (5, 10), (6, 7), (6, 11), (7, 8), (7, 12), (8, 9), (9, 10), (10, 11), (11, 12)]
def seed13EsB : List (List Bool × List Bool) := [(B0,B1),(B0,B5),(B0,B8),(B0,B12),(B1,B2),(B1,B6),(B1,B9),(B2,B3),(B2,B7),(B2,B10),(B3,B4),(B3,B8),(B3,B11),(B4,B5),(B4,B9),(B4,B12),(B5,B6),(B5,B10),(B6,B7),(B6,B11),(B7,B8),(B7,B12),(B8,B9),(B9,B10),(B10,B11),(B11,B12)]
def seed13ET : BTrie (Option (List Bool × List Bool)) := .node (.node (.node (.node (.node (.node (.leaf (some (B0, B1))) (.leaf (some (B0, B5)))) (.node (.leaf (some (B0, B8))) (.leaf (some (B0, B12))))) (.node (.node (.leaf (some (B1, B2))) (.leaf (some (B1, B6)))) (.node (.leaf (some (B1, B9))) (.leaf (some (B2, B3)))))) (.node (.node (.node (.leaf (some (B2, B7))) (.leaf (some (B2, B10)))) (.node (.leaf (some (B3, B4))) (.leaf (some (B3, B8))))) (.node (.node (.leaf (some (B3, B11))) (.leaf (some (B4, B5)))) (.node (.leaf (some (B4, B9))) (.leaf (some (B4, B12))))))) (.node (.node (.node (.node (.leaf (some (B5, B6))) (.leaf (some (B5, B10)))) (.node (.leaf (some (B6, B7))) (.leaf (some (B6, B11))))) (.node (.node (.leaf (some (B7, B8))) (.leaf (some (B7, B12)))) (.node (.leaf (some (B8, B9))) (.leaf (some (B9, B10)))))) (.node (.node (.node (.leaf (some (B10, B11))) (.leaf (some (B11, B12)))) (.leaf (none))) (.leaf (none))))) (.leaf (none))
def seed13 : Good4CritGraph :=
  mkGoodSeed 13 1 B1 seed13Rest seed13EsB seed13ET
    (.S B2 (.S B3 (.C K7) (.U B8 K2 K11 .c2 (.U B7 K8 K20 .c1 (.U B9 K6 K22 .c0 (.U B4 K14 K10 .c2 (.U B5 K1 K13 .c1 (.U B10 K9 K17 .c2 (.U B11 K12 K24 .c0 (.U B6 K19 K5 .c2 (.U B12 K3 K21 .c2 (.C K15)))))))))) (.U B8 K2 K11 .c1 (.U B7 K8 K20 .c2 (.U B6 K5 K18 .c0 (.U B11 K19 K12 .c1 (.U B10 K9 K24 .c2 (.U B5 K1 K17 .c1 (.U B4 K13 K10 .c0 (.U B9 K14 K6 .c2 (.C K23)))))))))) (.C K4) (.S B3 (.S B4 (.C K10) (.U B5 K1 K13 .c2 (.U B6 K5 K16 .c0 (.U B7 K18 K8 .c1 (.U B8 K2 K20 .c2 (.U B9 K6 K22 .c0 (.U B10 K23 K9 .c1 (.U B11 K12 K24 .c2 (.U B12 K3 K15 .c2 (.C K25))))))))) (.U B5 K1 K13 .c1 (.U B9 K6 K14 .c0 (.U B10 K23 K17 .c2 (.C K9))))) (.U B8 K2 K11 .c2 (.U B9 K6 K22 .c0 (.U B4 K14 K10 .c2 (.U B5 K1 K13 .c1 (.U B10 K23 K17 .c2 (.C K9)))))) (.C K7)))
    [.node (.node (.node (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c1)) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0)]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem seed13_is_4regular : ∀ v, v < 13 → degOf seed13.edges v = 4 :=
  checkExactReg4_sound 13 rfl

def seed14Rest : List Edge := [(0, 6), (0, 7), (0, 10), (1, 2), (1, 8), (1, 11), (2, 3), (2, 9), (2, 12), (3, 4), (3, 10), (3, 13), (4, 5), (4, 7), (4, 11), (5, 6), (5, 8), (5, 12), (6, 9), (6, 13), (7, 9), (7, 12), (8, 10), (8, 13), (9, 11), (10, 12), (11, 13)]
def seed14EsB : List (List Bool × List Bool) := [(B0,B1),(B0,B6),(B0,B7),(B0,B10),(B1,B2),(B1,B8),(B1,B11),(B2,B3),(B2,B9),(B2,B12),(B3,B4),(B3,B10),(B3,B13),(B4,B5),(B4,B7),(B4,B11),(B5,B6),(B5,B8),(B5,B12),(B6,B9),(B6,B13),(B7,B9),(B7,B12),(B8,B10),(B8,B13),(B9,B11),(B10,B12),(B11,B13)]
def seed14ET : BTrie (Option (List Bool × List Bool)) := .node (.node (.node (.node (.node (.node (.leaf (some (B0, B1))) (.leaf (some (B0, B6)))) (.node (.leaf (some (B0, B7))) (.leaf (some (B0, B10))))) (.node (.node (.leaf (some (B1, B2))) (.leaf (some (B1, B8)))) (.node (.leaf (some (B1, B11))) (.leaf (some (B2, B3)))))) (.node (.node (.node (.leaf (some (B2, B9))) (.leaf (some (B2, B12)))) (.node (.leaf (some (B3, B4))) (.leaf (some (B3, B10))))) (.node (.node (.leaf (some (B3, B13))) (.leaf (some (B4, B5)))) (.node (.leaf (some (B4, B7))) (.leaf (some (B4, B11))))))) (.node (.node (.node (.node (.leaf (some (B5, B6))) (.leaf (some (B5, B8)))) (.node (.leaf (some (B5, B12))) (.leaf (some (B6, B9))))) (.node (.node (.leaf (some (B6, B13))) (.leaf (some (B7, B9)))) (.node (.leaf (some (B7, B12))) (.leaf (some (B8, B10)))))) (.node (.node (.node (.leaf (some (B8, B13))) (.leaf (some (B9, B11)))) (.node (.leaf (some (B10, B12))) (.leaf (some (B11, B13))))) (.leaf (none))))) (.leaf (none))
def seed14 : Good4CritGraph :=
  mkGoodSeed 14 1 B1 seed14Rest seed14EsB seed14ET
    (.S B2 (.S B3 (.C K7) (.U B10 K3 K11 .c2 (.U B8 K5 K23 .c0 (.U B12 K9 K26 .c1 (.U B5 K17 K18 .c2 (.U B4 K10 K13 .c0 (.U B6 K1 K16 .c1 (.U B7 K2 K22 .c2 (.U B9 K8 K19 .c2 (.C K21))))))))) (.U B10 K3 K11 .c1 (.U B12 K9 K26 .c2 (.U B7 K2 K22 .c1 (.U B4 K14 K10 .c0 (.U B5 K13 K18 .c1 (.U B6 K1 K16 .c2 (.U B9 K8 K21 .c2 (.C K19))))))))) (.C K4) (.S B3 (.S B4 (.C K10) (.U B7 K2 K14 .c2 (.S B5 (.U B8 K17 K5 .c2 (.U B10 K3 K23 .c1 (.U B12 K18 K26 .c2 (.C K9)))) (.C K13) (.U B6 K1 K16 .c1 (.U B8 K5 K17 .c0 (.U B9 K19 K8 .c0 (.U B11 K25 K6 .c2 (.U B13 K12 K20 .c2 (.C K27)))))))) (.U B7 K2 K14 .c1 (.U B9 K21 K8 .c0 (.U B11 K25 K6 .c2 (.C K15))))) (.U B10 K3 K11 .c2 (.U B8 K5 K23 .c0 (.U B13 K24 K12 .c2 (.U B6 K1 K20 .c1 (.U B5 K17 K16 .c2 (.U B4 K10 K13 .c0 (.U B9 K19 K8 .c0 (.U B11 K15 K6 .c2 (.C K27))))))))) (.C K7)))
    [.node (.node (.node (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0)) (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c1)) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1))) (.node (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1))) (.node (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c2))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c2))) (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c1) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0)))) (.leaf .c0)]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem seed14_is_4regular : ∀ v, v < 14 → degOf seed14.edges v = 4 :=
  checkExactReg4_sound 14 rfl

def seed15Rest : List Edge := [(0, 2), (0, 8), (0, 10), (1, 2), (1, 7), (1, 12), (2, 3), (2, 14), (3, 4), (3, 8), (3, 11), (4, 6), (4, 11), (4, 12), (5, 6), (5, 8), (5, 10), (5, 14), (6, 7), (6, 9), (7, 12), (7, 13), (8, 12), (9, 10), (9, 11), (9, 13), (10, 14), (11, 13), (13, 14)]
def seed15EsB : List (List Bool × List Bool) := [(B0,B1),(B0,B2),(B0,B8),(B0,B10),(B1,B2),(B1,B7),(B1,B12),(B2,B3),(B2,B14),(B3,B4),(B3,B8),(B3,B11),(B4,B6),(B4,B11),(B4,B12),(B5,B6),(B5,B8),(B5,B10),(B5,B14),(B6,B7),(B6,B9),(B7,B12),(B7,B13),(B8,B12),(B9,B10),(B9,B11),(B9,B13),(B10,B14),(B11,B13),(B13,B14)]
def seed15ET : BTrie (Option (List Bool × List Bool)) := .node (.node (.node (.node (.node (.node (.leaf (some (B0, B1))) (.leaf (some (B0, B2)))) (.node (.leaf (some (B0, B8))) (.leaf (some (B0, B10))))) (.node (.node (.leaf (some (B1, B2))) (.leaf (some (B1, B7)))) (.node (.leaf (some (B1, B12))) (.leaf (some (B2, B3)))))) (.node (.node (.node (.leaf (some (B2, B14))) (.leaf (some (B3, B4)))) (.node (.leaf (some (B3, B8))) (.leaf (some (B3, B11))))) (.node (.node (.leaf (some (B4, B6))) (.leaf (some (B4, B11)))) (.node (.leaf (some (B4, B12))) (.leaf (some (B5, B6))))))) (.node (.node (.node (.node (.leaf (some (B5, B8))) (.leaf (some (B5, B10)))) (.node (.leaf (some (B5, B14))) (.leaf (some (B6, B7))))) (.node (.node (.leaf (some (B6, B9))) (.leaf (some (B7, B12)))) (.node (.leaf (some (B7, B13))) (.leaf (some (B8, B12)))))) (.node (.node (.node (.leaf (some (B9, B10))) (.leaf (some (B9, B11)))) (.node (.leaf (some (B9, B13))) (.leaf (some (B10, B14))))) (.node (.node (.leaf (some (B11, B13))) (.leaf (some (B13, B14)))) (.leaf (none)))))) (.leaf (none))
def seed15 : Good4CritGraph :=
  mkGoodSeed 15 1 B1 seed15Rest seed15EsB seed15ET
    (.U B2 K1 K4 .c2 (.S B3 (.S B4 (.C K9) (.U B11 K11 K13 .c2 (.S B6 (.U B7 K19 K5 .c2 (.U B9 K20 K25 .c1 (.U B10 K3 K24 .c2 (.U B5 K15 K17 .c1 (.U B8 K2 K16 .c2 (.U B12 K6 K21 .c0 (.U B13 K26 K22 .c0 (.U B14 K29 K18 .c2 (.C K8))))))))) (.C K12) (.U B7 K5 K19 .c0 (.U B12 K21 K6 .c2 (.U B8 K2 K23 .c1 (.U B5 K16 K15 .c0 (.U B13 K22 K28 .c1 (.U B9 K26 K20 .c0 (.U B14 K18 K29 .c2 (.C K8)))))))))) (.U B11 K11 K13 .c1 (.U B12 K6 K14 .c0 (.U B7 K21 K5 .c2 (.U B13 K28 K22 .c0 (.U B9 K26 K25 .c2 (.U B10 K3 K24 .c1 (.U B14 K29 K27 .c2 (.C K8))))))))) (.U B8 K2 K10 .c2 (.U B12 K6 K23 .c0 (.U B4 K14 K9 .c2 (.U B7 K21 K5 .c2 (.U B11 K11 K13 .c0 (.U B13 K28 K22 .c1 (.U B9 K25 K26 .c2 (.U B10 K3 K24 .c1 (.U B5 K17 K16 .c0 (.U B6 K15 K12 .c1 (.U B14 K18 K27 .c2 (.C K8)))))))))))) (.C K7)))
    [.node (.node (.node (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c2) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c2) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c1)) (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c2)) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c2)) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c1)) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c2)) (.leaf .c0))) (.leaf .c0)]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem seed15_is_4regular : ∀ v, v < 15 → degOf seed15.edges v = 4 :=
  checkExactReg4_sound 15 rfl

def seed16Rest : List Edge := [(0, 4), (0, 9), (0, 13), (1, 3), (1, 5), (1, 6), (1, 7), (2, 8), (2, 10), (2, 12), (2, 15), (3, 8), (3, 12), (4, 10), (4, 11), (4, 14), (5, 7), (5, 13), (5, 14), (6, 9), (6, 11), (6, 13), (7, 8), (7, 9), (8, 14), (9, 12), (10, 11), (10, 12), (11, 15), (13, 15), (14, 15)]
def seed16EsB : List (List Bool × List Bool) := [(B0,B3),(B0,B4),(B0,B9),(B0,B13),(B1,B3),(B1,B5),(B1,B6),(B1,B7),(B2,B8),(B2,B10),(B2,B12),(B2,B15),(B3,B8),(B3,B12),(B4,B10),(B4,B11),(B4,B14),(B5,B7),(B5,B13),(B5,B14),(B6,B9),(B6,B11),(B6,B13),(B7,B8),(B7,B9),(B8,B14),(B9,B12),(B10,B11),(B10,B12),(B11,B15),(B13,B15),(B14,B15)]
def seed16ET : BTrie (Option (List Bool × List Bool)) := .node (.node (.node (.node (.node (.node (.leaf (some (B0, B3))) (.leaf (some (B0, B4)))) (.node (.leaf (some (B0, B9))) (.leaf (some (B0, B13))))) (.node (.node (.leaf (some (B1, B3))) (.leaf (some (B1, B5)))) (.node (.leaf (some (B1, B6))) (.leaf (some (B1, B7)))))) (.node (.node (.node (.leaf (some (B2, B8))) (.leaf (some (B2, B10)))) (.node (.leaf (some (B2, B12))) (.leaf (some (B2, B15))))) (.node (.node (.leaf (some (B3, B8))) (.leaf (some (B3, B12)))) (.node (.leaf (some (B4, B10))) (.leaf (some (B4, B11))))))) (.node (.node (.node (.node (.leaf (some (B4, B14))) (.leaf (some (B5, B7)))) (.node (.leaf (some (B5, B13))) (.leaf (some (B5, B14))))) (.node (.node (.leaf (some (B6, B9))) (.leaf (some (B6, B11)))) (.node (.leaf (some (B6, B13))) (.leaf (some (B7, B8)))))) (.node (.node (.node (.leaf (some (B7, B9))) (.leaf (some (B8, B14)))) (.node (.leaf (some (B9, B12))) (.leaf (some (B10, B11))))) (.node (.node (.leaf (some (B10, B12))) (.leaf (some (B11, B15)))) (.node (.leaf (some (B13, B15))) (.leaf (some (B14, B15)))))))) (.leaf (none))
def seed16 : Good4CritGraph :=
  mkGoodSeed 16 3 B3 seed16Rest seed16EsB seed16ET
    (.S B1 (.S B4 (.C K1) (.S B5 (.C K5) (.U B7 K7 K17 .c2 (.U B8 K12 K23 .c0 (.U B9 K2 K24 .c1 (.U B6 K6 K20 .c2 (.U B11 K15 K21 .c0 (.U B10 K27 K14 .c2 (.U B2 K8 K9 .c1 (.U B12 K10 K28 .c0 (.U B13 K3 K18 .c2 (.C K22)))))))))) (.U B7 K7 K17 .c1 (.U B9 K2 K24 .c2 (.U B6 K6 K20 .c1 (.U B12 K13 K26 .c0 (.U B10 K28 K14 .c2 (.U B2 K10 K9 .c1 (.U B11 K15 K27 .c0 (.U B13 K3 K22 .c2 (.C K18)))))))))) (.S B5 (.C K5) (.U B7 K7 K17 .c2 (.U B8 K12 K23 .c0 (.U B9 K2 K24 .c1 (.U B6 K6 K20 .c2 (.U B13 K3 K18 .c2 (.C K22)))))) (.U B7 K7 K17 .c1 (.U B9 K2 K24 .c2 (.U B6 K6 K20 .c1 (.U B11 K21 K15 .c0 (.U B10 K27 K14 .c1 (.U B12 K13 K26 .c0 (.U B2 K10 K9 .c2 (.U B8 K12 K8 .c0 (.U B13 K3 K22 .c2 (.C K18)))))))))))) (.C K4) (.S B4 (.C K1) (.S B5 (.U B7 K17 K7 .c1 (.U B9 K2 K24 .c2 (.U B12 K13 K26 .c0 (.U B10 K28 K14 .c2 (.U B2 K10 K9 .c1 (.U B11 K15 K27 .c0 (.U B6 K21 K6 .c1 (.U B13 K3 K22 .c2 (.U B14 K19 K16 .c2 (.U B8 K8 K25 .c0 (.U B15 K29 K11 .c2 (.C K30)))))))))))) (.U B7 K17 K7 .c0 (.U B8 K23 K12 .c2 (.U B13 K3 K18 .c2 (.U B14 K16 K25 .c0 (.U B15 K31 K30 .c1 (.U B2 K11 K8 .c0 (.U B10 K9 K14 .c2 (.U B11 K15 K27 .c0 (.U B6 K21 K6 .c1 (.U B9 K2 K20 .c2 (.U B12 K10 K13 .c2 (.C K26)))))))))))) (.C K5)) (.S B5 (.U B7 K17 K7 .c1 (.U B9 K2 K24 .c2 (.U B12 K13 K26 .c0 (.U B10 K28 K14 .c1 (.U B2 K10 K9 .c2 (.U B8 K12 K8 .c0 (.U B11 K27 K15 .c0 (.U B6 K21 K6 .c1 (.U B13 K3 K22 .c2 (.U B14 K19 K16 .c1 (.U B15 K29 K31 .c2 (.C K11)))))))))))) (.U B7 K17 K7 .c0 (.U B8 K23 K12 .c2 (.U B13 K3 K18 .c2 (.U B14 K19 K16 .c0 (.U B15 K31 K30 .c1 (.U B2 K11 K8 .c0 (.U B10 K9 K14 .c1 (.U B11 K27 K15 .c0 (.U B6 K21 K6 .c1 (.U B9 K2 K20 .c2 (.U B12 K10 K13 .c2 (.C K26)))))))))))) (.C K5))))
    [.node (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c2)) (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.leaf .c0) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1))) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1))))) (.leaf .c0),.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.leaf .c0) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c1)) (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.leaf .c0) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c1)) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c2))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c1))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c1))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c1))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))))) (.leaf .c0),.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c1))))) (.leaf .c0),.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c1))) (.node (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c1))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c2) (.leaf .c0)))) (.leaf .c0)]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem seed16_is_4regular : ∀ v, v < 16 → degOf seed16.edges v = 4 :=
  checkExactReg4_sound 16 rfl

def seed17Rest : List Edge := [(0, 7), (0, 10), (0, 11), (1, 4), (1, 5), (1, 12), (1, 14), (2, 3), (2, 4), (2, 5), (3, 14), (3, 15), (3, 16), (4, 7), (4, 8), (5, 11), (5, 13), (6, 10), (6, 11), (6, 12), (6, 13), (7, 13), (7, 15), (8, 9), (8, 12), (8, 13), (9, 10), (9, 14), (9, 16), (10, 16), (11, 15), (12, 15), (14, 16)]
def seed17EsB : List (List Bool × List Bool) := [(B0,B2),(B0,B7),(B0,B10),(B0,B11),(B1,B4),(B1,B5),(B1,B12),(B1,B14),(B2,B3),(B2,B4),(B2,B5),(B3,B14),(B3,B15),(B3,B16),(B4,B7),(B4,B8),(B5,B11),(B5,B13),(B6,B10),(B6,B11),(B6,B12),(B6,B13),(B7,B13),(B7,B15),(B8,B9),(B8,B12),(B8,B13),(B9,B10),(B9,B14),(B9,B16),(B10,B16),(B11,B15),(B12,B15),(B14,B16)]
def seed17ET : BTrie (Option (List Bool × List Bool)) := .node (.node (.node (.node (.node (.node (.leaf (some (B0, B2))) (.leaf (some (B0, B7)))) (.node (.leaf (some (B0, B10))) (.leaf (some (B0, B11))))) (.node (.node (.leaf (some (B1, B4))) (.leaf (some (B1, B5)))) (.node (.leaf (some (B1, B12))) (.leaf (some (B1, B14)))))) (.node (.node (.node (.leaf (some (B2, B3))) (.leaf (some (B2, B4)))) (.node (.leaf (some (B2, B5))) (.leaf (some (B3, B14))))) (.node (.node (.leaf (some (B3, B15))) (.leaf (some (B3, B16)))) (.node (.leaf (some (B4, B7))) (.leaf (some (B4, B8))))))) (.node (.node (.node (.node (.leaf (some (B5, B11))) (.leaf (some (B5, B13)))) (.node (.leaf (some (B6, B10))) (.leaf (some (B6, B11))))) (.node (.node (.leaf (some (B6, B12))) (.leaf (some (B6, B13)))) (.node (.leaf (some (B7, B13))) (.leaf (some (B7, B15)))))) (.node (.node (.node (.leaf (some (B8, B9))) (.leaf (some (B8, B12)))) (.node (.leaf (some (B8, B13))) (.leaf (some (B9, B10))))) (.node (.node (.leaf (some (B9, B14))) (.leaf (some (B9, B16)))) (.node (.leaf (some (B10, B16))) (.leaf (some (B11, B15)))))))) (.node (.node (.node (.node (.node (.leaf (some (B12, B15))) (.leaf (some (B14, B16)))) (.leaf (none))) (.leaf (none))) (.leaf (none))) (.leaf (none)))
def seed17 : Good4CritGraph :=
  mkGoodSeed 17 2 B2 seed17Rest seed17EsB seed17ET
    (.S B3 (.S B4 (.S B1 (.C K4) (.U B14 K11 K7 .c2 (.U B16 K13 K33 .c1 (.U B9 K29 K28 .c0 (.U B10 K2 K30 .c2 (.S B5 (.S B6 (.U B12 K20 K6 .c2 (.U B8 K15 K25 .c1 (.U B13 K17 K26 .c2 (.U B7 K1 K22 .c1 (.U B15 K12 K23 .c2 (.C K32)))))) (.U B11 K3 K19 .c2 (.U B13 K17 K21 .c2 (.U B7 K1 K22 .c1 (.U B8 K15 K26 .c1 (.U B15 K12 K23 .c2 (.C K31)))))) (.C K18)) (.C K5) (.U B11 K3 K16 .c1 (.U B6 K19 K18 .c0 (.U B12 K20 K6 .c2 (.U B8 K15 K25 .c1 (.U B13 K21 K26 .c2 (.C K17))))))))))) (.U B5 K10 K5 .c0 (.U B14 K11 K7 .c1 (.U B16 K13 K33 .c2 (.U B9 K28 K29 .c0 (.U B10 K2 K30 .c1 (.S B6 (.U B12 K20 K6 .c1 (.U B8 K15 K25 .c2 (.U B13 K17 K26 .c1 (.U B7 K1 K22 .c2 (.U B15 K12 K32 .c2 (.C K23)))))) (.C K18) (.U B11 K3 K19 .c1 (.U B13 K17 K21 .c1 (.U B7 K1 K22 .c2 (.U B8 K15 K26 .c2 (.U B15 K12 K31 .c2 (.C K23))))))))))))) (.C K9) (.U B7 K1 K14 .c1 (.U B15 K12 K23 .c2 (.U B11 K3 K31 .c1 (.S B1 (.U B5 K5 K10 .c2 (.U B12 K6 K32 .c1 (.U B8 K25 K15 .c0 (.U B13 K26 K22 .c2 (.C K17))))) (.U B12 K6 K32 .c0 (.U B6 K20 K19 .c2 (.U B8 K25 K15 .c1 (.U B10 K2 K18 .c1 (.U B13 K22 K21 .c0 (.U B5 K17 K5 .c2 (.U B14 K11 K7 .c2 (.U B9 K24 K28 .c0 (.U B16 K13 K30 .c2 (.C K33)))))))))) (.C K4)))))) (.C K8) (.S B4 (.S B1 (.C K4) (.U B14 K7 K11 .c0 (.U B16 K33 K13 .c1 (.U B9 K28 K29 .c2 (.U B8 K15 K24 .c1 (.U B10 K2 K30 .c2 (.C K27)))))) (.U B5 K10 K5 .c0 (.S B7 (.C K1) (.U B13 K17 K22 .c2 (.U B8 K15 K26 .c1 (.U B12 K25 K6 .c0 (.U B6 K20 K21 .c1 (.U B10 K2 K18 .c2 (.U B9 K24 K27 .c0 (.U B11 K3 K19 .c2 (.U B14 K28 K7 .c1 (.U B15 K32 K23 .c2 (.C K12)))))))))) (.U B13 K17 K22 .c1 (.U B8 K15 K26 .c2 (.S B6 (.U B12 K20 K6 .c1 (.U B15 K32 K12 .c0 (.S B9 (.U B14 K28 K7 .c1 (.U B16 K29 K33 .c2 (.C K13))) (.U B10 K2 K27 .c2 (.U B14 K28 K7 .c0 (.U B16 K33 K29 .c2 (.C K13)))) (.C K24)))) (.C K21) (.U B10 K2 K18 .c1 (.U B9 K27 K24 .c0 (.U B11 K3 K19 .c1 (.U B14 K28 K7 .c1 (.U B15 K31 K12 .c0 (.U B12 K32 K6 .c1 (.U B16 K29 K30 .c2 (.C K13)))))))))))))) (.C K9) (.U B7 K1 K14 .c1 (.U B15 K23 K12 .c0 (.S B1 (.U B5 K5 K10 .c2 (.U B11 K3 K16 .c1 (.U B13 K22 K17 .c0 (.U B6 K21 K19 .c2 (.U B8 K26 K15 .c1 (.U B10 K2 K18 .c1 (.U B12 K6 K25 .c2 (.C K20)))))))) (.U B12 K32 K6 .c2 (.U B14 K7 K11 .c0 (.U B16 K33 K13 .c1 (.U B9 K28 K29 .c2 (.U B10 K2 K30 .c2 (.C K27)))))) (.C K4))))))
    [.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c1) (.leaf .c2)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c1) (.leaf .c2)))) (.leaf .c0),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c1)) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c1)) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c1)) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c1)) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c1)) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c1)) (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c1)) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)) (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)) (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c2)))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c2)))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c2)) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c1)) (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c2)))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.leaf .c2))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0))]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem seed17_is_4regular : ∀ v, v < 17 → degOf seed17.edges v = 4 :=
  checkExactReg4_sound 17 rfl

def seed18Rest : List Edge := [(0, 6), (0, 7), (0, 8), (1, 3), (1, 11), (1, 15), (1, 17), (2, 3), (2, 4), (2, 6), (3, 4), (3, 15), (4, 11), (4, 14), (5, 6), (5, 9), (5, 14), (5, 16), (6, 16), (7, 8), (7, 13), (7, 15), (8, 16), (8, 17), (9, 10), (9, 12), (9, 14), (10, 11), (10, 12), (10, 13), (11, 17), (12, 15), (12, 16), (13, 14), (13, 17)]
def seed18EsB : List (List Bool × List Bool) := [(B0,B2),(B0,B6),(B0,B7),(B0,B8),(B1,B3),(B1,B11),(B1,B15),(B1,B17),(B2,B3),(B2,B4),(B2,B6),(B3,B4),(B3,B15),(B4,B11),(B4,B14),(B5,B6),(B5,B9),(B5,B14),(B5,B16),(B6,B16),(B7,B8),(B7,B13),(B7,B15),(B8,B16),(B8,B17),(B9,B10),(B9,B12),(B9,B14),(B10,B11),(B10,B12),(B10,B13),(B11,B17),(B12,B15),(B12,B16),(B13,B14),(B13,B17)]
def seed18ET : BTrie (Option (List Bool × List Bool)) := .node (.node (.node (.node (.node (.node (.leaf (some (B0, B2))) (.leaf (some (B0, B6)))) (.node (.leaf (some (B0, B7))) (.leaf (some (B0, B8))))) (.node (.node (.leaf (some (B1, B3))) (.leaf (some (B1, B11)))) (.node (.leaf (some (B1, B15))) (.leaf (some (B1, B17)))))) (.node (.node (.node (.leaf (some (B2, B3))) (.leaf (some (B2, B4)))) (.node (.leaf (some (B2, B6))) (.leaf (some (B3, B4))))) (.node (.node (.leaf (some (B3, B15))) (.leaf (some (B4, B11)))) (.node (.leaf (some (B4, B14))) (.leaf (some (B5, B6))))))) (.node (.node (.node (.node (.leaf (some (B5, B9))) (.leaf (some (B5, B14)))) (.node (.leaf (some (B5, B16))) (.leaf (some (B6, B16))))) (.node (.node (.leaf (some (B7, B8))) (.leaf (some (B7, B13)))) (.node (.leaf (some (B7, B15))) (.leaf (some (B8, B16)))))) (.node (.node (.node (.leaf (some (B8, B17))) (.leaf (some (B9, B10)))) (.node (.leaf (some (B9, B12))) (.leaf (some (B9, B14))))) (.node (.node (.leaf (some (B10, B11))) (.leaf (some (B10, B12)))) (.node (.leaf (some (B10, B13))) (.leaf (some (B11, B17)))))))) (.node (.node (.node (.node (.node (.leaf (some (B12, B15))) (.leaf (some (B12, B16)))) (.node (.leaf (some (B13, B14))) (.leaf (some (B13, B17))))) (.leaf (none))) (.leaf (none))) (.leaf (none)))
def seed18 : Good4CritGraph :=
  mkGoodSeed 18 2 B2 seed18Rest seed18EsB seed18ET
    (.U B6 K1 K10 .c2 (.S B3 (.U B4 K11 K9 .c2 (.S B1 (.C K4) (.U B11 K5 K13 .c0 (.U B15 K12 K6 .c2 (.U B7 K2 K22 .c1 (.U B8 K3 K20 .c2 (.U B17 K31 K7 .c2 (.C K24)))))) (.U B15 K12 K6 .c1 (.U B7 K2 K22 .c2 (.U B8 K3 K20 .c1 (.U B16 K23 K19 .c0 (.U B5 K18 K15 .c1 (.U B12 K33 K32 .c2 (.U B9 K16 K26 .c0 (.U B10 K25 K29 .c1 (.U B11 K28 K5 .c0 (.U B13 K30 K21 .c0 (.U B14 K27 K17 .c2 (.C K14)))))))))))))) (.C K8) (.U B4 K9 K11 .c0 (.S B1 (.U B15 K6 K12 .c1 (.U B7 K2 K22 .c2 (.U B8 K3 K20 .c1 (.U B16 K23 K19 .c0 (.U B5 K18 K15 .c1 (.U B12 K33 K32 .c2 (.U B9 K16 K26 .c0 (.U B10 K25 K29 .c1 (.U B11 K5 K28 .c2 (.U B13 K30 K21 .c0 (.U B14 K14 K17 .c2 (.U B17 K7 K24 .c2 (.C K31))))))))))))) (.U B11 K13 K5 .c2 (.U B15 K6 K12 .c0 (.U B17 K7 K31 .c0 (.S B5 (.U B16 K18 K19 .c1 (.U B8 K3 K23 .c2 (.U B7 K2 K20 .c1 (.U B12 K32 K33 .c2 (.U B9 K16 K26 .c1 (.U B10 K25 K28 .c0 (.U B13 K30 K21 .c2 (.U B14 K14 K27 .c2 (.C K34))))))))) (.U B14 K14 K17 .c2 (.U B9 K16 K27 .c0 (.U B10 K25 K28 .c1 (.U B12 K26 K29 .c2 (.U B13 K35 K30 .c2 (.C K34)))))) (.C K15))))) (.C K4)))))
    [.node (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))))) (.leaf .c0),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0)))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c2)) (.node (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c2))) (.node (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c2))) (.node (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c2))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c1)) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c2))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c1))))) (.leaf .c0),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0))))) (.leaf .c0)]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem seed18_is_4regular : ∀ v, v < 18 → degOf seed18.edges v = 4 :=
  checkExactReg4_sound 18 rfl

def seed19Rest : List Edge := [(0, 12), (0, 13), (0, 14), (1, 2), (1, 7), (1, 11), (1, 13), (2, 13), (2, 14), (3, 9), (3, 11), (3, 12), (3, 15), (4, 6), (4, 10), (4, 17), (4, 18), (5, 6), (5, 11), (5, 16), (5, 17), (6, 7), (6, 9), (7, 14), (7, 16), (8, 9), (8, 10), (8, 15), (8, 16), (9, 11), (10, 12), (10, 16), (12, 18), (13, 17), (14, 15), (15, 18), (17, 18)]
def seed19EsB : List (List Bool × List Bool) := [(B0,B2),(B0,B12),(B0,B13),(B0,B14),(B1,B2),(B1,B7),(B1,B11),(B1,B13),(B2,B13),(B2,B14),(B3,B9),(B3,B11),(B3,B12),(B3,B15),(B4,B6),(B4,B10),(B4,B17),(B4,B18),(B5,B6),(B5,B11),(B5,B16),(B5,B17),(B6,B7),(B6,B9),(B7,B14),(B7,B16),(B8,B9),(B8,B10),(B8,B15),(B8,B16),(B9,B11),(B10,B12),(B10,B16),(B12,B18),(B13,B17),(B14,B15),(B15,B18),(B17,B18)]
def seed19ET : BTrie (Option (List Bool × List Bool)) := .node (.node (.node (.node (.node (.node (.leaf (some (B0, B2))) (.leaf (some (B0, B12)))) (.node (.leaf (some (B0, B13))) (.leaf (some (B0, B14))))) (.node (.node (.leaf (some (B1, B2))) (.leaf (some (B1, B7)))) (.node (.leaf (some (B1, B11))) (.leaf (some (B1, B13)))))) (.node (.node (.node (.leaf (some (B2, B13))) (.leaf (some (B2, B14)))) (.node (.leaf (some (B3, B9))) (.leaf (some (B3, B11))))) (.node (.node (.leaf (some (B3, B12))) (.leaf (some (B3, B15)))) (.node (.leaf (some (B4, B6))) (.leaf (some (B4, B10))))))) (.node (.node (.node (.node (.leaf (some (B4, B17))) (.leaf (some (B4, B18)))) (.node (.leaf (some (B5, B6))) (.leaf (some (B5, B11))))) (.node (.node (.leaf (some (B5, B16))) (.leaf (some (B5, B17)))) (.node (.leaf (some (B6, B7))) (.leaf (some (B6, B9)))))) (.node (.node (.node (.leaf (some (B7, B14))) (.leaf (some (B7, B16)))) (.node (.leaf (some (B8, B9))) (.leaf (some (B8, B10))))) (.node (.node (.leaf (some (B8, B15))) (.leaf (some (B8, B16)))) (.node (.leaf (some (B9, B11))) (.leaf (some (B10, B12)))))))) (.node (.node (.node (.node (.node (.leaf (some (B10, B16))) (.leaf (some (B12, B18)))) (.node (.leaf (some (B13, B17))) (.leaf (some (B14, B15))))) (.node (.node (.leaf (some (B15, B18))) (.leaf (some (B17, B18)))) (.leaf (none)))) (.leaf (none))) (.leaf (none)))
def seed19 : Good4CritGraph :=
  mkGoodSeed 19 2 B2 seed19Rest seed19EsB seed19ET
    (.U B13 K2 K8 .c2 (.U B1 K4 K7 .c0 (.U B14 K3 K9 .c2 (.U B7 K5 K24 .c1 (.S B6 (.S B4 (.C K14) (.U B17 K16 K34 .c0 (.U B18 K37 K17 .c2 (.U B12 K1 K33 .c1 (.S B3 (.U B15 K13 K35 .c1 (.S B5 (.C K18) (.U B11 K6 K19 .c2 (.U B9 K10 K30 .c1 (.S B8 (.U B10 K27 K15 .c2 (.U B16 K29 K20 .c2 (.C K32))) (.C K26) (.U B10 K15 K27 .c0 (.U B16 K32 K20 .c2 (.C K29)))))) (.U B11 K6 K19 .c1 (.U B9 K10 K30 .c2 (.U B8 K28 K26 .c0 (.U B10 K27 K15 .c2 (.U B16 K29 K25 .c2 (.C K20)))))))) (.C K12) (.U B9 K23 K10 .c1 (.U B11 K6 K30 .c2 (.C K11))))))) (.S B5 (.C K18) (.U B11 K6 K19 .c2 (.U B9 K23 K30 .c1 (.U B3 K10 K11 .c0 (.U B15 K13 K35 .c1 (.U B17 K21 K16 .c0 (.U B18 K37 K36 .c2 (.C K17))))))) (.U B11 K6 K19 .c1 (.U B9 K23 K30 .c2 (.U B3 K11 K10 .c0 (.U B15 K13 K35 .c1 (.U B8 K28 K26 .c0 (.U B10 K27 K15 .c1 (.U B12 K1 K31 .c2 (.U B16 K29 K25 .c2 (.C K20))))))))))) (.C K22) (.S B4 (.U B17 K16 K34 .c1 (.U B5 K21 K18 .c0 (.U B16 K20 K25 .c2 (.U B10 K15 K32 .c1 (.U B8 K27 K29 .c0 (.U B9 K26 K23 .c1 (.U B11 K6 K30 .c2 (.U B3 K10 K11 .c0 (.U B12 K1 K31 .c2 (.U B15 K13 K35 .c1 (.U B18 K17 K36 .c2 (.C K33)))))))))))) (.U B17 K16 K34 .c0 (.U B5 K21 K18 .c1 (.U B11 K6 K19 .c2 (.U B18 K37 K17 .c2 (.U B12 K1 K33 .c1 (.U B3 K12 K11 .c0 (.U B9 K10 K23 .c1 (.U B15 K13 K35 .c1 (.S B8 (.U B10 K27 K15 .c2 (.U B16 K29 K20 .c2 (.C K32))) (.C K26) (.U B10 K15 K27 .c0 (.U B16 K32 K20 .c2 (.C K29)))))))))))) (.C K14)))))))
    [.node (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0)) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c1))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c2))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0))]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem seed19_is_4regular : ∀ v, v < 19 → degOf seed19.edges v = 4 :=
  checkExactReg4_sound 19 rfl

def seed20Rest : List Edge := [(0, 9), (0, 10), (0, 14), (1, 2), (1, 11), (1, 15), (2, 3), (2, 12), (2, 16), (3, 4), (3, 13), (3, 17), (4, 5), (4, 14), (4, 18), (5, 6), (5, 15), (5, 19), (6, 7), (6, 10), (6, 16), (7, 8), (7, 11), (7, 17), (8, 9), (8, 12), (8, 18), (9, 13), (9, 19), (10, 12), (10, 18), (11, 13), (11, 19), (12, 14), (13, 15), (14, 16), (15, 17), (16, 18), (17, 19)]
def seed20EsB : List (List Bool × List Bool) := [(B0,B1),(B0,B9),(B0,B10),(B0,B14),(B1,B2),(B1,B11),(B1,B15),(B2,B3),(B2,B12),(B2,B16),(B3,B4),(B3,B13),(B3,B17),(B4,B5),(B4,B14),(B4,B18),(B5,B6),(B5,B15),(B5,B19),(B6,B7),(B6,B10),(B6,B16),(B7,B8),(B7,B11),(B7,B17),(B8,B9),(B8,B12),(B8,B18),(B9,B13),(B9,B19),(B10,B12),(B10,B18),(B11,B13),(B11,B19),(B12,B14),(B13,B15),(B14,B16),(B15,B17),(B16,B18),(B17,B19)]
def seed20ET : BTrie (Option (List Bool × List Bool)) := .node (.node (.node (.node (.node (.node (.leaf (some (B0, B1))) (.leaf (some (B0, B9)))) (.node (.leaf (some (B0, B10))) (.leaf (some (B0, B14))))) (.node (.node (.leaf (some (B1, B2))) (.leaf (some (B1, B11)))) (.node (.leaf (some (B1, B15))) (.leaf (some (B2, B3)))))) (.node (.node (.node (.leaf (some (B2, B12))) (.leaf (some (B2, B16)))) (.node (.leaf (some (B3, B4))) (.leaf (some (B3, B13))))) (.node (.node (.leaf (some (B3, B17))) (.leaf (some (B4, B5)))) (.node (.leaf (some (B4, B14))) (.leaf (some (B4, B18))))))) (.node (.node (.node (.node (.leaf (some (B5, B6))) (.leaf (some (B5, B15)))) (.node (.leaf (some (B5, B19))) (.leaf (some (B6, B7))))) (.node (.node (.leaf (some (B6, B10))) (.leaf (some (B6, B16)))) (.node (.leaf (some (B7, B8))) (.leaf (some (B7, B11)))))) (.node (.node (.node (.leaf (some (B7, B17))) (.leaf (some (B8, B9)))) (.node (.leaf (some (B8, B12))) (.leaf (some (B8, B18))))) (.node (.node (.leaf (some (B9, B13))) (.leaf (some (B9, B19)))) (.node (.leaf (some (B10, B12))) (.leaf (some (B10, B18)))))))) (.node (.node (.node (.node (.node (.leaf (some (B11, B13))) (.leaf (some (B11, B19)))) (.node (.leaf (some (B12, B14))) (.leaf (some (B13, B15))))) (.node (.node (.leaf (some (B14, B16))) (.leaf (some (B15, B17)))) (.node (.leaf (some (B16, B18))) (.leaf (some (B17, B19)))))) (.leaf (none))) (.leaf (none)))
def seed20 : Good4CritGraph :=
  mkGoodSeed 20 1 B1 seed20Rest seed20EsB seed20ET
    (.S B2 (.S B3 (.C K7) (.S B4 (.S B5 (.C K13) (.S B6 (.S B7 (.C K19) (.S B8 (.S B9 (.C K1) (.S B10 (.C K2) (.U B12 K8 K30 .c2 (.U B14 K3 K34 .c1 (.U B16 K9 K36 .c2 (.U B18 K15 K31 .c2 (.C K38))))) (.U B12 K8 K30 .c1 (.U B14 K3 K34 .c2 (.U B16 K9 K36 .c1 (.U B18 K15 K38 .c2 (.C K31)))))) (.U B13 K11 K28 .c0 (.U B11 K32 K5 .c2 (.U B15 K35 K6 .c2 (.U B17 K12 K37 .c0 (.U B19 K39 K18 .c2 (.C K29))))))) (.C K22) (.U B9 K1 K25 .c1 (.U B12 K8 K26 .c1 (.U B10 K2 K30 .c2 (.U B14 K3 K34 .c2 (.U B16 K9 K36 .c1 (.U B18 K15 K38 .c2 (.C K27)))))))) (.U B11 K5 K23 .c0 (.U B13 K32 K11 .c2 (.U B9 K1 K28 .c1 (.U B8 K25 K22 .c0 (.U B15 K6 K35 .c0 (.U B17 K37 K12 .c2 (.C K24)))))))) (.C K16) (.U B10 K2 K20 .c1 (.U B12 K8 K30 .c2 (.U B14 K3 K34 .c1 (.U B16 K9 K36 .c2 (.C K21)))))) (.U B15 K6 K17 .c0 (.U B13 K35 K11 .c2 (.U B9 K1 K28 .c1 (.U B11 K5 K32 .c0 (.U B17 K37 K12 .c2 (.U B7 K23 K24 .c1 (.U B6 K19 K16 .c0 (.U B19 K33 K29 .c2 (.C K18)))))))))) (.C K10) (.U B14 K3 K14 .c1 (.U B12 K8 K34 .c2 (.U B10 K2 K30 .c1 (.U B16 K9 K36 .c2 (.U B6 K20 K21 .c0 (.U B5 K16 K13 .c1 (.U B18 K31 K15 .c0 (.U B8 K27 K26 .c1 (.U B7 K19 K22 .c2 (.U B9 K1 K25 .c2 (.U B11 K5 K23 .c0 (.U B13 K32 K11 .c2 (.C K28)))))))))))))) (.S B4 (.S B5 (.C K13) (.S B6 (.S B7 (.C K19) (.U B17 K24 K12 .c0 (.U B15 K37 K6 .c2 (.U B19 K39 K18 .c2 (.U B9 K1 K29 .c1 (.U B11 K5 K33 .c0 (.U B13 K32 K28 .c2 (.C K11))))))) (.U B11 K5 K23 .c0 (.U B13 K32 K11 .c1 (.U B9 K1 K28 .c2 (.U B19 K33 K18 .c2 (.C K29)))))) (.C K16) (.U B10 K2 K20 .c1 (.U B12 K8 K30 .c2 (.U B14 K3 K34 .c1 (.U B16 K9 K36 .c2 (.C K21)))))) (.U B15 K6 K17 .c0 (.U B13 K35 K11 .c1 (.U B9 K1 K28 .c2 (.U B17 K37 K12 .c1 (.U B19 K39 K18 .c0 (.U B11 K33 K5 .c2 (.U B7 K24 K23 .c0 (.U B6 K19 K16 .c1 (.U B8 K22 K25 .c1 (.U B10 K2 K20 .c2 (.U B12 K8 K26 .c2 (.C K30))))))))))))) (.U B14 K3 K14 .c2 (.U B12 K8 K34 .c1 (.U B10 K2 K30 .c2 (.U B16 K9 K36 .c1 (.U B6 K21 K20 .c0 (.U B5 K16 K13 .c2 (.U B15 K6 K17 .c0 (.U B13 K35 K11 .c1 (.U B9 K1 K28 .c2 (.U B8 K26 K25 .c0 (.U B17 K37 K12 .c1 (.U B7 K19 K24 .c2 (.U B11 K5 K23 .c0 (.U B18 K27 K15 .c2 (.C K31))))))))))))))) (.C K10))) (.C K4) (.S B3 (.S B4 (.C K10) (.U B14 K3 K14 .c2 (.S B5 (.U B15 K17 K6 .c2 (.U B13 K11 K35 .c1 (.U B9 K1 K28 .c2 (.U B17 K12 K37 .c1 (.U B19 K18 K39 .c2 (.C K29)))))) (.C K13) (.U B15 K6 K17 .c0 (.S B6 (.U B16 K21 K9 .c1 (.S B7 (.C K19) (.U B17 K12 K24 .c2 (.S B8 (.U B12 K26 K8 .c1 (.U B10 K2 K30 .c2 (.U B18 K27 K15 .c2 (.C K31)))) (.C K22) (.U B9 K1 K25 .c1 (.U B13 K11 K28 .c2 (.U B11 K5 K32 .c0 (.U B18 K15 K27 .c0 (.U B19 K33 K29 .c2 (.C K18)))))))) (.U B11 K5 K23 .c0 (.U B17 K12 K24 .c1 (.U B19 K33 K39 .c2 (.C K18)))))) (.U B10 K2 K20 .c2 (.U B16 K21 K9 .c0 (.U B18 K38 K15 .c2 (.C K31)))) (.C K16))))) (.U B14 K3 K14 .c1 (.U B12 K34 K8 .c0 (.U B16 K36 K9 .c0 (.U B18 K38 K15 .c1 (.U B8 K26 K27 .c2 (.U B9 K1 K25 .c1 (.U B10 K2 K31 .c2 (.U B6 K21 K20 .c1 (.U B5 K16 K13 .c0 (.U B7 K19 K22 .c0 (.U B11 K23 K5 .c2 (.U B13 K11 K28 .c2 (.C K32)))))))))))))) (.S B4 (.S B5 (.C K13) (.S B6 (.U B16 K21 K9 .c1 (.U B14 K3 K36 .c2 (.U B18 K15 K38 .c2 (.U B10 K2 K31 .c1 (.U B12 K30 K8 .c0 (.U B8 K26 K27 .c1 (.U B7 K19 K22 .c2 (.U B9 K1 K25 .c2 (.U B11 K5 K23 .c0 (.U B13 K32 K11 .c2 (.C K28))))))))))) (.C K16) (.U B10 K2 K20 .c1 (.U B12 K30 K8 .c0 (.U B18 K15 K31 .c2 (.U B8 K26 K27 .c1 (.U B7 K22 K19 .c0 (.U B9 K1 K25 .c2 (.U B11 K23 K5 .c2 (.U B13 K11 K28 .c0 (.U B15 K35 K6 .c2 (.U B17 K24 K12 .c2 (.C K37)))))))))))) (.U B15 K6 K17 .c0 (.U B13 K35 K11 .c2 (.U B9 K1 K28 .c1 (.U B11 K5 K32 .c0 (.U B17 K37 K12 .c2 (.U B7 K23 K24 .c1 (.U B6 K19 K16 .c0 (.U B16 K21 K9 .c1 (.U B14 K3 K36 .c2 (.U B18 K15 K38 .c2 (.U B8 K22 K27 .c0 (.U B10 K2 K31 .c1 (.U B12 K26 K30 .c2 (.C K8))))))))))))))) (.C K10) (.U B14 K3 K14 .c1 (.U B12 K34 K8 .c0 (.U B16 K36 K9 .c0 (.U B18 K38 K15 .c1 (.U B8 K26 K27 .c2 (.U B9 K1 K25 .c1 (.U B10 K2 K31 .c2 (.U B6 K21 K20 .c1 (.U B5 K16 K13 .c0 (.U B7 K19 K22 .c0 (.U B11 K23 K5 .c2 (.U B13 K11 K32 .c0 (.U B15 K17 K6 .c2 (.U B17 K24 K12 .c2 (.C K37)))))))))))))))) (.C K7)))
    [.node (.node (.node (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.leaf .c0)) (.leaf .c0))]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem seed20_is_4regular : ∀ v, v < 20 → degOf seed20.edges v = 4 :=
  checkExactReg4_sound 20 rfl

def seed21Rest : List Edge := [(0, 5), (0, 9), (0, 12), (1, 6), (1, 8), (1, 19), (2, 13), (2, 14), (2, 16), (2, 17), (3, 5), (3, 6), (3, 7), (3, 18), (4, 7), (4, 15), (4, 16), (4, 19), (5, 9), (5, 20), (6, 16), (6, 17), (7, 15), (7, 19), (8, 9), (8, 11), (8, 18), (9, 10), (10, 13), (10, 15), (10, 18), (11, 12), (11, 14), (11, 19), (12, 14), (12, 18), (13, 14), (13, 20), (15, 20), (16, 17), (17, 20)]
def seed21EsB : List (List Bool × List Bool) := [(B0,B1),(B0,B5),(B0,B9),(B0,B12),(B1,B6),(B1,B8),(B1,B19),(B2,B13),(B2,B14),(B2,B16),(B2,B17),(B3,B5),(B3,B6),(B3,B7),(B3,B18),(B4,B7),(B4,B15),(B4,B16),(B4,B19),(B5,B9),(B5,B20),(B6,B16),(B6,B17),(B7,B15),(B7,B19),(B8,B9),(B8,B11),(B8,B18),(B9,B10),(B10,B13),(B10,B15),(B10,B18),(B11,B12),(B11,B14),(B11,B19),(B12,B14),(B12,B18),(B13,B14),(B13,B20),(B15,B20),(B16,B17),(B17,B20)]
def seed21ET : BTrie (Option (List Bool × List Bool)) := .node (.node (.node (.node (.node (.node (.leaf (some (B0, B1))) (.leaf (some (B0, B5)))) (.node (.leaf (some (B0, B9))) (.leaf (some (B0, B12))))) (.node (.node (.leaf (some (B1, B6))) (.leaf (some (B1, B8)))) (.node (.leaf (some (B1, B19))) (.leaf (some (B2, B13)))))) (.node (.node (.node (.leaf (some (B2, B14))) (.leaf (some (B2, B16)))) (.node (.leaf (some (B2, B17))) (.leaf (some (B3, B5))))) (.node (.node (.leaf (some (B3, B6))) (.leaf (some (B3, B7)))) (.node (.leaf (some (B3, B18))) (.leaf (some (B4, B7))))))) (.node (.node (.node (.node (.leaf (some (B4, B15))) (.leaf (some (B4, B16)))) (.node (.leaf (some (B4, B19))) (.leaf (some (B5, B9))))) (.node (.node (.leaf (some (B5, B20))) (.leaf (some (B6, B16)))) (.node (.leaf (some (B6, B17))) (.leaf (some (B7, B15)))))) (.node (.node (.node (.leaf (some (B7, B19))) (.leaf (some (B8, B9)))) (.node (.leaf (some (B8, B11))) (.leaf (some (B8, B18))))) (.node (.node (.leaf (some (B9, B10))) (.leaf (some (B10, B13)))) (.node (.leaf (some (B10, B15))) (.leaf (some (B10, B18)))))))) (.node (.node (.node (.node (.node (.leaf (some (B11, B12))) (.leaf (some (B11, B14)))) (.node (.leaf (some (B11, B19))) (.leaf (some (B12, B14))))) (.node (.node (.leaf (some (B12, B18))) (.leaf (some (B13, B14)))) (.node (.leaf (some (B13, B20))) (.leaf (some (B15, B20)))))) (.node (.node (.node (.leaf (some (B16, B17))) (.leaf (some (B17, B20)))) (.leaf (none))) (.leaf (none)))) (.leaf (none)))
def seed21 : Good4CritGraph :=
  mkGoodSeed 21 1 B1 seed21Rest seed21EsB seed21ET
    (.S B5 (.C K1) (.U B9 K2 K19 .c2 (.U B8 K5 K25 .c0 (.S B3 (.U B6 K12 K4 .c2 (.S B7 (.C K13) (.S B4 (.U B15 K16 K23 .c2 (.U B16 K17 K21 .c1 (.U B17 K40 K22 .c0 (.U B2 K10 K9 .c2 (.U B19 K18 K6 .c2 (.U B11 K26 K34 .c1 (.U B12 K3 K32 .c2 (.U B14 K33 K8 .c0 (.U B13 K37 K7 .c1 (.U B10 K29 K28 .c0 (.U B18 K14 K36 .c1 (.U B20 K41 K20 .c2 (.C K39))))))))))))) (.C K15) (.U B15 K23 K16 .c0 (.U B10 K30 K28 .c1 (.U B18 K14 K31 .c2 (.U B12 K3 K36 .c1 (.U B11 K26 K32 .c2 (.U B14 K35 K33 .c0 (.U B13 K37 K29 .c2 (.U B2 K8 K7 .c1 (.U B16 K9 K17 .c0 (.U B17 K40 K10 .c2 (.C K22)))))))))))) (.U B19 K6 K24 .c0 (.U B4 K18 K15 .c1 (.U B15 K16 K23 .c0 (.U B10 K30 K28 .c1 (.U B16 K17 K21 .c0 (.U B17 K40 K22 .c1 (.U B2 K9 K10 .c2 (.U B13 K29 K7 .c0 (.U B14 K37 K8 .c1 (.U B11 K26 K33 .c2 (.U B12 K3 K35 .c2 (.C K32)))))))))))))) (.C K11) (.U B6 K4 K12 .c0 (.U B18 K27 K14 .c1 (.U B10 K31 K28 .c0 (.U B12 K3 K36 .c2 (.U B11 K26 K32 .c1 (.U B14 K33 K35 .c0 (.S B2 (.C K8) (.U B13 K29 K7 .c2 (.U B16 K21 K9 .c2 (.U B17 K22 K10 .c2 (.C K40)))) (.U B13 K29 K7 .c1 (.U B16 K21 K9 .c1 (.U B17 K22 K40 .c2 (.C K10)))))))))))))) (.U B9 K2 K19 .c1 (.S B3 (.U B6 K12 K4 .c2 (.S B7 (.C K13) (.S B4 (.U B15 K16 K23 .c2 (.U B10 K28 K30 .c0 (.U B16 K17 K21 .c1 (.U B17 K40 K22 .c0 (.U B2 K10 K9 .c2 (.U B13 K29 K7 .c1 (.U B14 K37 K8 .c0 (.U B19 K18 K6 .c2 (.U B11 K33 K34 .c1 (.U B12 K3 K32 .c2 (.U B18 K14 K36 .c1 (.U B20 K41 K38 .c2 (.C K20))))))))))))) (.C K15) (.U B15 K23 K16 .c0 (.U B10 K30 K28 .c2 (.U B18 K14 K31 .c1 (.U B12 K3 K36 .c2 (.U B19 K6 K18 .c0 (.U B11 K34 K32 .c1 (.U B14 K33 K35 .c0 (.U B13 K37 K29 .c1 (.U B2 K8 K7 .c2 (.U B20 K39 K38 .c2 (.C K20)))))))))))) (.U B19 K6 K24 .c0 (.U B4 K18 K15 .c1 (.U B15 K16 K23 .c0 (.U B10 K30 K28 .c2 (.U B16 K17 K21 .c0 (.U B17 K40 K22 .c1 (.U B2 K9 K10 .c2 (.U B18 K14 K31 .c1 (.U B12 K3 K36 .c2 (.U B11 K34 K32 .c1 (.U B14 K33 K8 .c0 (.U B13 K37 K7 .c1 (.U B20 K39 K38 .c2 (.C K20)))))))))))))))) (.S B6 (.S B7 (.U B19 K24 K6 .c2 (.U B4 K15 K18 .c1 (.U B15 K23 K16 .c2 (.U B10 K28 K30 .c0 (.U B16 K21 K17 .c2 (.U B17 K22 K40 .c1 (.U B2 K10 K9 .c0 (.U B18 K31 K14 .c2 (.U B8 K5 K27 .c0 (.U B11 K26 K34 .c1 (.U B12 K3 K32 .c2 (.C K36)))))))))))) (.C K13) (.U B19 K6 K24 .c0 (.U B4 K18 K15 .c1 (.U B15 K16 K23 .c0 (.U B10 K30 K28 .c2 (.U B16 K21 K17 .c2 (.U B17 K22 K40 .c1 (.U B2 K10 K9 .c0 (.U B13 K7 K29 .c1 (.U B14 K8 K37 .c2 (.U B11 K34 K33 .c1 (.U B12 K3 K32 .c2 (.C K35))))))))))))) (.C K4) (.S B7 (.U B19 K24 K6 .c2 (.U B4 K15 K18 .c1 (.U B15 K23 K16 .c2 (.U B10 K28 K30 .c0 (.U B16 K17 K21 .c0 (.U B17 K40 K22 .c1 (.U B2 K9 K10 .c2 (.U B13 K29 K7 .c1 (.U B14 K37 K8 .c0 (.U B11 K33 K34 .c1 (.U B12 K3 K32 .c2 (.U B18 K31 K14 .c2 (.C K36))))))))))))) (.C K13) (.U B19 K6 K24 .c0 (.U B4 K18 K15 .c1 (.U B15 K16 K23 .c0 (.U B10 K30 K28 .c2 (.U B16 K17 K21 .c0 (.U B17 K40 K22 .c1 (.U B2 K9 K10 .c2 (.U B18 K14 K31 .c0 (.U B8 K27 K5 .c2 (.U B11 K34 K26 .c1 (.U B12 K3 K32 .c2 (.U B14 K33 K8 .c0 (.U B13 K37 K7 .c1 (.U B20 K39 K38 .c2 (.C K20))))))))))))))))) (.C K11))))
    [.node (.node (.node (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c2)) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))) (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c2)) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))) (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c2))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0)) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0)) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c2)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.leaf .c2) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.leaf .c2) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0)))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.leaf .c1) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0)) (.leaf .c0))]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem seed21_is_4regular : ∀ v, v < 21 → degOf seed21.edges v = 4 :=
  checkExactReg4_sound 21 rfl

def seed22Rest : List Edge := [(0, 10), (0, 11), (0, 14), (1, 2), (1, 12), (1, 15), (2, 3), (2, 13), (2, 16), (3, 4), (3, 14), (3, 17), (4, 5), (4, 15), (4, 18), (5, 6), (5, 16), (5, 19), (6, 7), (6, 17), (6, 20), (7, 8), (7, 18), (7, 21), (8, 9), (8, 11), (8, 19), (9, 10), (9, 12), (9, 20), (10, 13), (10, 21), (11, 13), (11, 20), (12, 14), (12, 21), (13, 15), (14, 16), (15, 17), (16, 18), (17, 19), (18, 20), (19, 21)]
def seed22EsB : List (List Bool × List Bool) := [(B0,B1),(B0,B10),(B0,B11),(B0,B14),(B1,B2),(B1,B12),(B1,B15),(B2,B3),(B2,B13),(B2,B16),(B3,B4),(B3,B14),(B3,B17),(B4,B5),(B4,B15),(B4,B18),(B5,B6),(B5,B16),(B5,B19),(B6,B7),(B6,B17),(B6,B20),(B7,B8),(B7,B18),(B7,B21),(B8,B9),(B8,B11),(B8,B19),(B9,B10),(B9,B12),(B9,B20),(B10,B13),(B10,B21),(B11,B13),(B11,B20),(B12,B14),(B12,B21),(B13,B15),(B14,B16),(B15,B17),(B16,B18),(B17,B19),(B18,B20),(B19,B21)]
def seed22ET : BTrie (Option (List Bool × List Bool)) := .node (.node (.node (.node (.node (.node (.leaf (some (B0, B1))) (.leaf (some (B0, B10)))) (.node (.leaf (some (B0, B11))) (.leaf (some (B0, B14))))) (.node (.node (.leaf (some (B1, B2))) (.leaf (some (B1, B12)))) (.node (.leaf (some (B1, B15))) (.leaf (some (B2, B3)))))) (.node (.node (.node (.leaf (some (B2, B13))) (.leaf (some (B2, B16)))) (.node (.leaf (some (B3, B4))) (.leaf (some (B3, B14))))) (.node (.node (.leaf (some (B3, B17))) (.leaf (some (B4, B5)))) (.node (.leaf (some (B4, B15))) (.leaf (some (B4, B18))))))) (.node (.node (.node (.node (.leaf (some (B5, B6))) (.leaf (some (B5, B16)))) (.node (.leaf (some (B5, B19))) (.leaf (some (B6, B7))))) (.node (.node (.leaf (some (B6, B17))) (.leaf (some (B6, B20)))) (.node (.leaf (some (B7, B8))) (.leaf (some (B7, B18)))))) (.node (.node (.node (.leaf (some (B7, B21))) (.leaf (some (B8, B9)))) (.node (.leaf (some (B8, B11))) (.leaf (some (B8, B19))))) (.node (.node (.leaf (some (B9, B10))) (.leaf (some (B9, B12)))) (.node (.leaf (some (B9, B20))) (.leaf (some (B10, B13)))))))) (.node (.node (.node (.node (.node (.leaf (some (B10, B21))) (.leaf (some (B11, B13)))) (.node (.leaf (some (B11, B20))) (.leaf (some (B12, B14))))) (.node (.node (.leaf (some (B12, B21))) (.leaf (some (B13, B15)))) (.node (.leaf (some (B14, B16))) (.leaf (some (B15, B17)))))) (.node (.node (.node (.leaf (some (B16, B18))) (.leaf (some (B17, B19)))) (.node (.leaf (some (B18, B20))) (.leaf (some (B19, B21))))) (.leaf (none)))) (.leaf (none)))
def seed22 : Good4CritGraph :=
  mkGoodSeed 22 1 B1 seed22Rest seed22EsB seed22ET
    (.S B2 (.S B3 (.C K7) (.U B14 K3 K11 .c2 (.U B12 K5 K35 .c0 (.U B16 K9 K38 .c1 (.S B4 (.U B5 K13 K17 .c2 (.U B15 K14 K6 .c2 (.U B13 K8 K37 .c1 (.U B10 K1 K31 .c2 (.U B9 K29 K28 .c1 (.U B11 K2 K33 .c2 (.U B8 K25 K26 .c0 (.U B17 K12 K39 .c0 (.U B6 K20 K16 .c1 (.U B7 K22 K19 .c2 (.U B18 K15 K40 .c2 (.C K23)))))))))))) (.C K10) (.U B5 K17 K13 .c0 (.U B15 K6 K14 .c0 (.U B17 K39 K12 .c2 (.U B6 K16 K20 .c1 (.U B18 K40 K15 .c0 (.U B7 K23 K19 .c2 (.U B19 K18 K41 .c1 (.U B8 K27 K22 .c0 (.U B20 K42 K21 .c2 (.U B9 K25 K30 .c1 (.U B10 K1 K28 .c2 (.U B11 K2 K34 .c1 (.U B13 K8 K33 .c2 (.C K31)))))))))))))))))) (.U B14 K3 K11 .c1 (.U B16 K9 K38 .c2 (.S B4 (.U B5 K13 K17 .c1 (.U B15 K14 K6 .c2 (.U B13 K8 K37 .c1 (.U B10 K1 K31 .c2 (.U B11 K2 K33 .c2 (.U B18 K15 K40 .c1 (.U B20 K42 K34 .c0 (.U B6 K21 K16 .c2 (.U B7 K23 K19 .c0 (.U B8 K22 K26 .c1 (.U B9 K30 K25 .c2 (.C K28)))))))))))) (.U B5 K13 K17 .c0 (.U B18 K15 K40 .c0 (.S B6 (.C K16) (.U B7 K23 K19 .c2 (.U B17 K20 K12 .c0 (.U B15 K39 K6 .c2 (.U B13 K8 K37 .c1 (.U B10 K1 K31 .c2 (.U B11 K2 K33 .c2 (.U B20 K42 K21 .c2 (.C K34)))))))) (.U B7 K23 K19 .c1 (.U B20 K42 K21 .c1 (.U B11 K2 K34 .c2 (.U B8 K22 K26 .c0 (.U B9 K25 K30 .c2 (.U B10 K1 K28 .c1 (.U B12 K5 K29 .c0 (.U B13 K8 K31 .c2 (.C K33)))))))))))) (.C K10))))) (.C K4) (.S B3 (.S B4 (.C K10) (.S B5 (.U B16 K17 K9 .c1 (.U B14 K3 K38 .c2 (.U B12 K5 K35 .c0 (.S B6 (.C K16) (.U B17 K12 K20 .c2 (.U B15 K6 K39 .c0 (.U B13 K37 K8 .c1 (.U B10 K1 K31 .c2 (.U B9 K29 K28 .c1 (.U B11 K2 K33 .c2 (.U B8 K25 K26 .c0 (.U B7 K22 K19 .c2 (.U B18 K15 K23 .c0 (.U B19 K18 K41 .c1 (.U B20 K42 K21 .c2 (.C K34)))))))))))) (.U B17 K12 K20 .c1 (.U B19 K18 K41 .c2 (.U B21 K36 K43 .c1 (.U B7 K24 K19 .c0 (.U B8 K22 K27 .c1 (.U B9 K29 K25 .c2 (.U B10 K1 K32 .c2 (.C K28)))))))))))) (.C K13) (.S B6 (.S B7 (.C K19) (.S B8 (.U B19 K27 K18 .c1 (.U B17 K12 K41 .c2 (.U B15 K6 K39 .c0 (.U B13 K37 K8 .c1 (.U B10 K1 K31 .c2 (.U B9 K25 K28 .c1 (.U B11 K2 K33 .c2 (.U B20 K21 K30 .c2 (.C K34))))))))) (.C K22) (.U B11 K2 K26 .c1 (.U B13 K33 K8 .c0 (.U B15 K37 K6 .c2 (.U B17 K12 K39 .c1 (.U B19 K41 K18 .c0 (.U B20 K21 K34 .c2 (.U B18 K15 K42 .c0 (.U B16 K40 K9 .c1 (.U B14 K3 K38 .c2 (.U B12 K5 K35 .c0 (.U B9 K29 K25 .c1 (.U B10 K1 K28 .c2 (.U B21 K36 K24 .c2 (.C K32))))))))))))))) (.U B18 K15 K23 .c0 (.U B16 K40 K9 .c1 (.U B14 K3 K38 .c2 (.U B12 K5 K35 .c0 (.U B21 K36 K24 .c1 (.U B10 K1 K32 .c2 (.U B9 K29 K28 .c1 (.U B8 K25 K22 .c0 (.U B19 K27 K43 .c2 (.C K18))))))))))) (.U B17 K12 K20 .c2 (.U B15 K6 K39 .c0 (.U B13 K37 K8 .c1 (.U B10 K1 K31 .c2 (.U B11 K2 K33 .c2 (.U B20 K21 K34 .c0 (.U B9 K30 K28 .c1 (.U B8 K25 K26 .c0 (.U B7 K22 K19 .c2 (.U B18 K42 K15 .c2 (.C K23))))))))))) (.C K16))) (.U B15 K6 K14 .c0 (.U B13 K37 K8 .c1 (.U B10 K1 K31 .c2 (.U B11 K2 K33 .c2 (.S B5 (.U B16 K17 K9 .c1 (.U B14 K3 K38 .c2 (.U B12 K5 K35 .c0 (.U B9 K29 K28 .c1 (.U B8 K25 K26 .c0 (.U B18 K40 K15 .c0 (.U B20 K42 K30 .c2 (.C K34)))))))) (.U B16 K17 K9 .c0 (.U B18 K40 K15 .c1 (.U B20 K42 K34 .c0 (.U B6 K21 K16 .c2 (.U B7 K23 K19 .c0 (.U B8 K22 K26 .c1 (.U B9 K30 K25 .c2 (.C K28)))))))) (.C K13))))))) (.U B14 K3 K11 .c2 (.U B12 K5 K35 .c0 (.S B4 (.U B15 K14 K6 .c2 (.U B17 K12 K39 .c0 (.S B5 (.C K13) (.U B6 K20 K16 .c2 (.U B16 K17 K9 .c0 (.U B19 K41 K18 .c2 (.U B21 K36 K43 .c1 (.U B7 K24 K19 .c0 (.U B8 K22 K27 .c1 (.U B9 K29 K25 .c2 (.U B10 K1 K32 .c2 (.C K28))))))))) (.U B6 K20 K16 .c1 (.U B19 K41 K18 .c1 (.U B21 K36 K43 .c2 (.U B7 K19 K24 .c0 (.U B8 K22 K27 .c2 (.U B9 K29 K25 .c1 (.U B10 K1 K28 .c2 (.C K32))))))))))) (.C K10) (.U B15 K6 K14 .c0 (.U B13 K37 K8 .c1 (.U B10 K1 K31 .c2 (.U B9 K29 K28 .c1 (.U B11 K2 K33 .c2 (.U B8 K25 K26 .c0 (.U B17 K39 K12 .c2 (.U B19 K27 K41 .c1 (.U B5 K18 K13 .c0 (.U B6 K16 K20 .c1 (.U B7 K22 K19 .c2 (.U B16 K17 K9 .c1 (.U B18 K40 K15 .c0 (.U B20 K42 K21 .c2 (.C K34)))))))))))))))))) (.C K7)))
    [.node (.node (.node (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c0) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c1)) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c1)) (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c2) (.leaf .c1))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c1))) (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c1)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))) (.node (.node (.leaf .c2) (.leaf .c1)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)) (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c1))) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0)) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c0))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c0) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c1) (.leaf .c2)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c0)) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c1)))) (.node (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.node (.leaf .c2) (.leaf .c1))) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2))) (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c0)) (.leaf .c2)) (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c2))))) (.node (.node (.node (.node (.leaf .c2) (.leaf .c1)) (.node (.leaf .c1) (.leaf .c0))) (.node (.leaf .c1) (.leaf .c0))) (.leaf .c0)),.node (.node (.node (.node (.node (.leaf .c0) (.leaf .c1)) (.node (.leaf .c2) (.leaf .c0))) (.node (.node (.leaf .c1) (.leaf .c0)) (.node (.leaf .c2) (.leaf .c0)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.leaf .c1) (.leaf .c2))) (.node (.leaf .c0) (.leaf .c2)))) (.node (.node (.node (.leaf .c1) (.leaf .c2)) (.node (.node (.leaf .c0) (.leaf .c2)) (.leaf .c0))) (.leaf .c0))]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem seed22_is_4regular : ∀ v, v < 22 → degOf seed22.edges v = 4 :=
  checkExactReg4_sound 22 rfl

def canonicalBasis12To22 : SeedBasis12To22 := {
  s12 := seed12
  z12 := 6
  tail12 := seed12Tail
  hs12_n := rfl
  hs12_rest := rfl
  s13 := seed13, hs13_n := rfl
  s14 := seed14, hs14_n := rfl
  s15 := seed15, hs15_n := rfl
  s16 := seed16, hs16_n := rfl
  s17 := seed17, hs17_n := rfl
  s18 := seed18, hs18_n := rfl
  s19 := seed19, hs19_n := rfl
  s20 := seed20, hs20_n := rfl
  s21 := seed21, hs21_n := rfl
  s22 := seed22, hs22_n := rfl
}

def erdos1032Graph (n : Nat) : Good4CritGraph :=
  buildGraphGe12 canonicalBasis12To22 n

/-- Main unconditional theorem: for EVERY integer `n >= 12`, `erdos1032Graph n` is an
    explicit `n`-vertex simple proper-subgraph 4-critical graph with minimum degree `>= 4`. -/
theorem erdos1032_explicit_four_critical_min_deg_four_all_n_ge_12 (n : Nat) (hn : 12 ≤ n) :
    let G := erdos1032Graph n
    G.n = n ∧
    NoDupEdges G.edges ∧
    (∀ e, e ∈ G.edges → e.1 < e.2 ∧ e.2 < n) ∧
    IsEdge4Critical G.edges ∧
    (∀ w, w < n → Has3Col (deleteVertexEdges G.edges w)) ∧
    (∀ w, w < n → 4 ≤ degOf G.edges w) :=
  buildGraphGe12_all_orders canonicalBasis12To22 n hn

end AlpLab.Konu12.Erdos1032AllGe12

#print axioms AlpLab.Konu12.Erdos1032AllGe12.evalUP_sound
#print axioms AlpLab.Konu12.Erdos1032AllGe12.checkAllDelB_sound
#print axioms AlpLab.Konu12.Erdos1032AllGe12.seed12
#print axioms AlpLab.Konu12.Erdos1032AllGe12.seed16
#print axioms AlpLab.Konu12.Erdos1032AllGe12.seed17
#print axioms AlpLab.Konu12.Erdos1032AllGe12.seed22
#print axioms AlpLab.Konu12.Erdos1032AllGe12.hajosRaw_properties
#print axioms AlpLab.Konu12.Erdos1032AllGe12.erdos1032_explicit_four_critical_min_deg_four_all_n_ge_12
