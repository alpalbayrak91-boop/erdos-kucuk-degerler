/-
  BitemporalSheafMorseSync.lean
  Pure-Init Lean 4.36.0 mirror for Curry-Ghrist-Nanda (arXiv:1312.6454)
  Discrete Morse cellular sheaf capsule collapse & H^1 obstruction witnesses.
  Package: STRAT-EA96D09EDD | Zero Mathlib, zero sorry.
-/
set_option autoImplicit false

namespace AlpLab.BitemporalSheafMorseSync

structure AbGroup where
  carrier   : Type
  zero      : carrier
  add       : carrier -> carrier -> carrier
  neg       : carrier -> carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add  : ∀ a, add zero a = a
  add_zero  : ∀ a, add a zero = a
  add_comm  : ∀ a b, add a b = add b a
  add_neg   : ∀ a, add a (neg a) = zero

namespace AbGroup
def sub (G : AbGroup) (a b : G.carrier) : G.carrier := G.add a (G.neg b)
theorem neg_add (G : AbGroup) (a : G.carrier) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm]; exact G.add_neg a
theorem eq_neg_of_add_eq_zero (G : AbGroup) {a b : G.carrier}
    (h : G.add a b = G.zero) : a = G.neg b := by
  have h1 : G.add (G.add a b) (G.neg b) = G.add G.zero (G.neg b) :=
    congrArg (fun t => G.add t (G.neg b)) h
  rw [G.add_assoc, G.add_neg, G.add_zero, G.zero_add] at h1
  exact h1
theorem neg_zero (G : AbGroup) : G.neg G.zero = G.zero :=
  (eq_neg_of_add_eq_zero G (G.zero_add G.zero)).symm
theorem neg_add_distrib (G : AbGroup) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h : G.add (G.add (G.neg a) (G.neg b)) (G.add a b) = G.zero := by
    rw [G.add_assoc, ← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a,
        G.add_assoc a (G.neg b) b, neg_add, G.add_zero, neg_add]
  exact (eq_neg_of_add_eq_zero G h).symm
theorem add_four_swap (G : AbGroup) (a b c d : G.carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, ← G.add_assoc b c d, G.add_comm b c, G.add_assoc c b d, ← G.add_assoc]
end AbGroup

abbrev intAbGroup : AbGroup where
  carrier   := Int
  zero      := 0
  add       := Int.add
  neg       := Int.neg
  add_assoc := Int.add_assoc
  zero_add  := Int.zero_add
  add_zero  := Int.add_zero
  add_comm  := Int.add_comm
  add_neg   := Int.add_right_neg

abbrev int2AbGroup : AbGroup where
  carrier   := Int × Int
  zero      := (0, 0)
  add       := fun a b => (a.1 + b.1, a.2 + b.2)
  neg       := fun a => (-a.1, -a.2)
  add_assoc := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    show (a1 + b1 + c1, a2 + b2 + c2) = (a1 + (b1 + c1), a2 + (b2 + c2))
    rw [Int.add_assoc, Int.add_assoc]
  zero_add  := by
    intro ⟨a1, a2⟩
    show (0 + a1, 0 + a2) = (a1, a2)
    rw [Int.zero_add, Int.zero_add]
  add_zero  := by
    intro ⟨a1, a2⟩
    show (a1 + 0, a2 + 0) = (a1, a2)
    rw [Int.add_zero, Int.add_zero]
  add_comm  := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩
    show (a1 + b1, a2 + b2) = (b1 + a1, b2 + a2)
    rw [Int.add_comm a1 b1, Int.add_comm a2 b2]
  add_neg   := by
    intro ⟨a1, a2⟩
    show (a1 + (-a1), a2 + (-a2)) = (0, 0)
    rw [Int.add_right_neg, Int.add_right_neg]

structure GroupHom (G H : AbGroup) where
  fn      : G.carrier -> H.carrier
  map_add : ∀ a b, fn (G.add a b) = H.add (fn a) (fn b)

namespace GroupHom
theorem map_zero {G H : AbGroup} (f : GroupHom G H) : f.fn G.zero = H.zero := by
  have h1 := f.map_add G.zero G.zero
  rw [G.zero_add] at h1
  have h2 := congrArg (fun t => H.add t (H.neg (f.fn G.zero))) h1
  rw [H.add_neg, H.add_assoc, H.add_neg, H.add_zero] at h2
  exact h2.symm
theorem map_neg {G H : AbGroup} (f : GroupHom G H) (a : G.carrier) :
    f.fn (G.neg a) = H.neg (f.fn a) := by
  have h : H.add (f.fn (G.neg a)) (f.fn a) = H.zero := by
    rw [← f.map_add, G.neg_add, f.map_zero]
  exact H.eq_neg_of_add_eq_zero h
abbrev id (G : AbGroup) : GroupHom G G where
  fn := fun x => x; map_add := fun _ _ => rfl
abbrev negHom (G : AbGroup) : GroupHom G G where
  fn := fun x => G.neg x; map_add := fun a b => G.neg_add_distrib a b
abbrev zeroHom (G H : AbGroup) : GroupHom G H where
  fn := fun _ => H.zero; map_add := fun _ _ => (H.zero_add H.zero).symm
end GroupHom

def sumList (G : AbGroup) : List Nat -> (Nat -> G.carrier) -> G.carrier
  | [],      _ => G.zero
  | x :: xs, f => G.add (f x) (sumList G xs f)

inductive NoDup : List Nat -> Prop
  | nil : NoDup []
  | cons {x : Nat} {xs : List Nat} : x ∉ xs -> NoDup xs -> NoDup (x :: xs)

def sumRanks (rk : Nat -> Nat) : List Nat -> Int
  | []      => 0
  | x :: xs => (rk x : Int) + sumRanks rk xs

structure ParamSheaf1 where
  verts    : List Nat
  edges    : List Nat
  verts_nd : NoDup verts
  edges_nd : NoDup edges
  stalk0   : Nat -> AbGroup
  stalk1   : Nat -> AbGroup
  rank0    : Nat -> Nat
  rank1    : Nat -> Nat
  block    : (v e : Nat) -> GroupHom (stalk0 v) (stalk1 e)

abbrev Cochain0 (K : ParamSheaf1) : Type := (v : Nat) -> (K.stalk0 v).carrier
abbrev Cochain1 (K : ParamSheaf1) : Type := (e : Nat) -> (K.stalk1 e).carrier

def coboundary (K : ParamSheaf1) (s : Cochain0 K) (e : Nat) : (K.stalk1 e).carrier :=
  sumList (K.stalk1 e) K.verts (fun v => (K.block v e).fn (s v))

def IsGlobalSection (K : ParamSheaf1) (s : Cochain0 K) : Prop :=
  ∀ e, e ∈ K.edges -> coboundary K s e = (K.stalk1 e).zero

def H1Vanishes (K : ParamSheaf1) : Prop :=
  ∀ c : Cochain1 K, ∃ s : Cochain0 K, ∀ e, e ∈ K.edges -> coboundary K s e = c e

def eulerChar (K : ParamSheaf1) : Int :=
  sumRanks K.rank0 K.verts - sumRanks K.rank1 K.edges

abbrev chain3Sheaf : ParamSheaf1 where
  verts    := [0, 1, 2]
  edges    := [0, 1]
  verts_nd := NoDup.cons (by intro h; cases h with | tail _ h1 => cases h1 with | tail _ h2 => cases h2)
                (NoDup.cons (by intro h; cases h with | tail _ h1 => cases h1)
                  (NoDup.cons (by intro h; cases h) NoDup.nil))
  edges_nd := NoDup.cons (by intro h; cases h with | tail _ h1 => cases h1)
                (NoDup.cons (by intro h; cases h) NoDup.nil)
  stalk0   := fun _ => intAbGroup
  stalk1   := fun _ => intAbGroup
  rank0    := fun _ => 1
  rank1    := fun _ => 1
  block    := fun v e =>
    if e = 0 then
      if v = 1 then GroupHom.id intAbGroup
      else if v = 0 then GroupHom.negHom intAbGroup
      else GroupHom.zeroHom intAbGroup intAbGroup
    else if e = 1 then
      if v = 2 then GroupHom.id intAbGroup
      else if v = 1 then GroupHom.negHom intAbGroup
      else GroupHom.zeroHom intAbGroup intAbGroup
    else GroupHom.zeroHom intAbGroup intAbGroup

theorem chain3_euler : eulerChar chain3Sheaf = 1 := rfl

theorem chain3_h1_vanishes : H1Vanishes chain3Sheaf := by
  intro c
  refine ⟨fun v => if v = 0 then (0 : Int) else if v = 1 then c 0 else c 0 + c 1, ?_⟩
  intro e he
  cases he with
  | head =>
    change (-(0 : Int) + (c 0 + ((0 : Int) + (0 : Int)))) = c 0
    omega
  | tail _ h1 =>
    cases h1 with
    | head =>
      change ((0 : Int) + (-(c 0) + ((c 0 + c 1) + (0 : Int)))) = c 1
      omega
    | tail _ h2 => cases h2

abbrev chain2Sheaf : ParamSheaf1 where
  verts    := [1, 2]
  edges    := [1]
  verts_nd := NoDup.cons (by intro h; cases h with | tail _ h1 => cases h1)
                (NoDup.cons (by intro h; cases h) NoDup.nil)
  edges_nd := NoDup.cons (by intro h; cases h) NoDup.nil
  stalk0   := fun _ => intAbGroup
  stalk1   := fun _ => intAbGroup
  rank0    := fun _ => 1
  rank1    := fun _ => 1
  block    := fun v e =>
    if e = 1 then
      if v = 2 then GroupHom.id intAbGroup
      else if v = 1 then GroupHom.negHom intAbGroup
      else GroupHom.zeroHom intAbGroup intAbGroup
    else GroupHom.zeroHom intAbGroup intAbGroup

abbrev pointSheaf : ParamSheaf1 where
  verts    := [2]
  edges    := []
  verts_nd := NoDup.cons (by intro h; cases h) NoDup.nil
  edges_nd := NoDup.nil
  stalk0   := fun _ => intAbGroup
  stalk1   := fun _ => intAbGroup
  rank0    := fun _ => 1
  rank1    := fun _ => 1
  block    := fun _ _ => GroupHom.zeroHom intAbGroup intAbGroup

theorem morse_collapse_chain3_euler_inv :
    eulerChar chain3Sheaf = eulerChar chain2Sheaf ∧
    eulerChar chain2Sheaf = eulerChar pointSheaf := ⟨rfl, rfl⟩

def restrictChain3ToPoint (s : Cochain0 chain3Sheaf) : Int := s 2
def liftPointToChain3 (x : Int) : Cochain0 chain3Sheaf := fun _ => x

theorem morse_lift_is_global_section (x : Int) :
    IsGlobalSection chain3Sheaf (liftPointToChain3 x) := by
  intro e he
  cases he with
  | head =>
    change (-x + (x + ((0 : Int) + (0 : Int)))) = (0 : Int)
    omega
  | tail _ h1 =>
    cases h1 with
    | head =>
      change ((0 : Int) + (-x + (x + (0 : Int)))) = (0 : Int)
      omega
    | tail _ h2 => cases h2

theorem morse_restrict_lift_id (x : Int) :
    restrictChain3ToPoint (liftPointToChain3 x) = x := rfl

theorem morse_lift_restrict_id (s : Cochain0 chain3Sheaf)
    (hs : IsGlobalSection chain3Sheaf s) :
    ∀ v, v ∈ chain3Sheaf.verts -> liftPointToChain3 (restrictChain3ToPoint s) v = s v := by
  let a : Int := s 0
  let b : Int := s 1
  let d : Int := s 2
  have h0 : (-a + (b + (0 + 0))) = 0 := hs 0 (List.Mem.head _)
  have h1 : (0 + (-b + (d + 0))) = 0 := hs 1 (List.Mem.tail _ (List.Mem.head _))
  intro v hv
  cases hv with
  | head =>
    show d = a
    omega
  | tail _ hv1 =>
    cases hv1 with
    | head =>
      show d = b
      omega
    | tail _ hv2 =>
      cases hv2 with
      | head => rfl
      | tail _ hv3 => cases hv3

abbrev twistedCycle3Sheaf : ParamSheaf1 where
  verts    := [0, 1, 2]
  edges    := [0, 1, 2]
  verts_nd := chain3Sheaf.verts_nd
  edges_nd := chain3Sheaf.verts_nd
  stalk0   := fun _ => intAbGroup
  stalk1   := fun _ => intAbGroup
  rank0    := fun _ => 1
  rank1    := fun _ => 1
  block    := fun v e =>
    if e = 0 then
      if v = 1 then GroupHom.id intAbGroup
      else if v = 0 then GroupHom.negHom intAbGroup
      else GroupHom.zeroHom intAbGroup intAbGroup
    else if e = 1 then
      if v = 2 then GroupHom.id intAbGroup
      else if v = 1 then GroupHom.negHom intAbGroup
      else GroupHom.zeroHom intAbGroup intAbGroup
    else if e = 2 then
      if v = 0 then GroupHom.id intAbGroup
      else if v = 2 then GroupHom.id intAbGroup
      else GroupHom.zeroHom intAbGroup intAbGroup
    else GroupHom.zeroHom intAbGroup intAbGroup

theorem twistedCycle3_euler : eulerChar twistedCycle3Sheaf = 0 := rfl

theorem twistedCycle3_not_h1_vanishes : ¬ H1Vanishes twistedCycle3Sheaf := by
  intro h
  let c : Cochain1 twistedCycle3Sheaf := fun e => if e = 2 then (1 : Int) else (0 : Int)
  obtain ⟨s, hs⟩ := h c
  let a : Int := s 0
  let b : Int := s 1
  let d : Int := s 2
  have h0 : (-a + (b + (0 + 0))) = 0 := hs 0 (List.Mem.head _)
  have h1 : (0 + (-b + (d + 0))) = 0 := hs 1 (List.Mem.tail _ (List.Mem.head _))
  have h2 : (a + (0 + (d + 0))) = 1 := hs 2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  omega

theorem twistedCycle3_only_zero_global_section :
    ∀ s : Cochain0 twistedCycle3Sheaf, IsGlobalSection twistedCycle3Sheaf s ->
      (s 0 : Int) = 0 ∧ (s 1 : Int) = 0 ∧ (s 2 : Int) = 0 := by
  intro s hs
  let a : Int := s 0
  let b : Int := s 1
  let d : Int := s 2
  have h0 : (-a + (b + (0 + 0))) = 0 := hs 0 (List.Mem.head _)
  have h1 : (0 + (-b + (d + 0))) = 0 := hs 1 (List.Mem.tail _ (List.Mem.head _))
  have h2 : (a + (0 + (d + 0))) = 0 := hs 2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  show a = 0 ∧ b = 0 ∧ d = 0
  omega

abbrev untwistedCycle3Sheaf : ParamSheaf1 where
  verts    := [0, 1, 2]
  edges    := [0, 1, 2]
  verts_nd := twistedCycle3Sheaf.verts_nd
  edges_nd := twistedCycle3Sheaf.edges_nd
  stalk0   := fun _ => intAbGroup
  stalk1   := fun _ => intAbGroup
  rank0    := fun _ => 1
  rank1    := fun _ => 1
  block    := fun v e =>
    if e = 0 then
      if v = 1 then GroupHom.id intAbGroup
      else if v = 0 then GroupHom.negHom intAbGroup
      else GroupHom.zeroHom intAbGroup intAbGroup
    else if e = 1 then
      if v = 2 then GroupHom.id intAbGroup
      else if v = 1 then GroupHom.negHom intAbGroup
      else GroupHom.zeroHom intAbGroup intAbGroup
    else if e = 2 then
      if v = 0 then GroupHom.id intAbGroup
      else if v = 2 then GroupHom.negHom intAbGroup
      else GroupHom.zeroHom intAbGroup intAbGroup
    else GroupHom.zeroHom intAbGroup intAbGroup

theorem untwistedCycle3_euler : eulerChar untwistedCycle3Sheaf = 0 := rfl

theorem untwistedCycle3_not_h1_vanishes : ¬ H1Vanishes untwistedCycle3Sheaf := by
  intro h
  let c : Cochain1 untwistedCycle3Sheaf := fun e => if e = 2 then (1 : Int) else (0 : Int)
  obtain ⟨s, hs⟩ := h c
  let a : Int := s 0
  let b : Int := s 1
  let d : Int := s 2
  have h0 : (-a + (b + (0 + 0))) = 0 := hs 0 (List.Mem.head _)
  have h1 : (0 + (-b + (d + 0))) = 0 := hs 1 (List.Mem.tail _ (List.Mem.head _))
  have h2 : (a + (0 + (-d + 0))) = 1 := hs 2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  omega

abbrev frustratedDiamond5Sheaf : ParamSheaf1 where
  verts    := [0, 1, 2, 3]
  edges    := [0, 1, 2, 3, 4]
  verts_nd := NoDup.cons (by intro h; cases h with | tail _ h1 => cases h1 with | tail _ h2 => cases h2 with | tail _ h3 => cases h3)
                (NoDup.cons (by intro h; cases h with | tail _ h1 => cases h1 with | tail _ h2 => cases h2)
                  (NoDup.cons (by intro h; cases h with | tail _ h1 => cases h1)
                    (NoDup.cons (by intro h; cases h) NoDup.nil)))
  edges_nd := NoDup.cons (by intro h; cases h with | tail _ h1 => cases h1 with | tail _ h2 => cases h2 with | tail _ h3 => cases h3 with | tail _ h4 => cases h4)
                (NoDup.cons (by intro h; cases h with | tail _ h1 => cases h1 with | tail _ h2 => cases h2 with | tail _ h3 => cases h3)
                  (NoDup.cons (by intro h; cases h with | tail _ h1 => cases h1 with | tail _ h2 => cases h2)
                    (NoDup.cons (by intro h; cases h with | tail _ h1 => cases h1)
                      (NoDup.cons (by intro h; cases h) NoDup.nil))))
  stalk0   := fun _ => int2AbGroup
  stalk1   := fun _ => int2AbGroup
  rank0    := fun _ => 2
  rank1    := fun _ => 2
  block    := fun v e =>
    if e = 0 then
      if v = 1 then GroupHom.id int2AbGroup
      else if v = 0 then GroupHom.negHom int2AbGroup
      else GroupHom.zeroHom int2AbGroup int2AbGroup
    else if e = 1 then
      if v = 2 then GroupHom.id int2AbGroup
      else if v = 1 then GroupHom.negHom int2AbGroup
      else GroupHom.zeroHom int2AbGroup int2AbGroup
    else if e = 2 then
      if v = 3 then GroupHom.id int2AbGroup
      else if v = 2 then GroupHom.negHom int2AbGroup
      else GroupHom.zeroHom int2AbGroup int2AbGroup
    else if e = 3 then
      if v = 0 then GroupHom.id int2AbGroup
      else if v = 3 then GroupHom.negHom int2AbGroup
      else GroupHom.zeroHom int2AbGroup int2AbGroup
    else if e = 4 then
      if v = 0 then GroupHom.id int2AbGroup
      else if v = 2 then GroupHom.id int2AbGroup
      else GroupHom.zeroHom int2AbGroup int2AbGroup
    else GroupHom.zeroHom int2AbGroup int2AbGroup

theorem frustratedDiamond5_euler : eulerChar frustratedDiamond5Sheaf = -2 := rfl

theorem frustratedDiamond5_not_h1_vanishes : ¬ H1Vanishes frustratedDiamond5Sheaf := by
  intro h
  let c : Cochain1 frustratedDiamond5Sheaf := fun e => if e = 0 then ((1 : Int), (0 : Int)) else ((0 : Int), (0 : Int))
  obtain ⟨s, hs⟩ := h c
  let a1 : Int := (s 0).1
  let b1 : Int := (s 1).1
  let c1 : Int := (s 2).1
  let d1 : Int := (s 3).1
  have h0 : (-a1 + (b1 + (0 + (0 + 0)))) = 1 :=
    congrArg Prod.fst (hs 0 (List.Mem.head _))
  have h1 : (0 + (-b1 + (c1 + (0 + 0)))) = 0 :=
    congrArg Prod.fst (hs 1 (List.Mem.tail _ (List.Mem.head _)))
  have h2 : (0 + (0 + (-c1 + (d1 + 0)))) = 0 :=
    congrArg Prod.fst (hs 2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have h3 : (a1 + (0 + (0 + (-d1 + 0)))) = 0 :=
    congrArg Prod.fst (hs 3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  omega

theorem frustratedDiamond5_only_zero_global_section :
    ∀ s : Cochain0 frustratedDiamond5Sheaf, IsGlobalSection frustratedDiamond5Sheaf s ->
      s 0 = (0, 0) ∧ s 1 = (0, 0) ∧ s 2 = (0, 0) ∧ s 3 = (0, 0) := by
  intro s hs
  have h0 := hs 0 (List.Mem.head _)
  have h1 := hs 1 (List.Mem.tail _ (List.Mem.head _))
  have h2 := hs 2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have h3 := hs 3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have h4 := hs 4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have f0 : (-(s 0).1 + ((s 1).1 + (0 + (0 + 0)))) = 0 := congrArg Prod.fst h0
  have f1 : (0 + (-(s 1).1 + ((s 2).1 + (0 + 0)))) = 0 := congrArg Prod.fst h1
  have f2 : (0 + (0 + (-(s 2).1 + ((s 3).1 + 0)))) = 0 := congrArg Prod.fst h2
  have f3 : ((s 0).1 + (0 + (0 + (-(s 3).1 + 0)))) = 0 := congrArg Prod.fst h3
  have f4 : ((s 0).1 + (0 + ((s 2).1 + (0 + 0)))) = 0 := congrArg Prod.fst h4
  have g0 : (-(s 0).2 + ((s 1).2 + (0 + (0 + 0)))) = 0 := congrArg Prod.snd h0
  have g1 : (0 + (-(s 1).2 + ((s 2).2 + (0 + 0)))) = 0 := congrArg Prod.snd h1
  have g2 : (0 + (0 + (-(s 2).2 + ((s 3).2 + 0)))) = 0 := congrArg Prod.snd h2
  have g3 : ((s 0).2 + (0 + (0 + (-(s 3).2 + 0)))) = 0 := congrArg Prod.snd h3
  have g4 : ((s 0).2 + (0 + ((s 2).2 + (0 + 0)))) = 0 := congrArg Prod.snd h4
  cases hs0 : s 0 with
  | mk x0 y0 =>
    cases hs1 : s 1 with
    | mk x1 y1 =>
      cases hs2 : s 2 with
      | mk x2 y2 =>
        cases hs3 : s 3 with
        | mk x3 y3 =>
          simp only [hs0, hs1, hs2, hs3] at f0 f1 f2 f3 f4 g0 g1 g2 g3 g4
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [show x0 = 0 by omega, show y0 = 0 by omega]
          · rw [show x1 = 0 by omega, show y1 = 0 by omega]
          · rw [show x2 = 0 by omega, show y2 = 0 by omega]
          · rw [show x3 = 0 by omega, show y3 = 0 by omega]

#print axioms chain3_euler
#print axioms chain3_h1_vanishes
#print axioms morse_collapse_chain3_euler_inv
#print axioms morse_lift_is_global_section
#print axioms morse_restrict_lift_id
#print axioms morse_lift_restrict_id
#print axioms twistedCycle3_euler
#print axioms twistedCycle3_not_h1_vanishes
#print axioms twistedCycle3_only_zero_global_section
#print axioms untwistedCycle3_euler
#print axioms untwistedCycle3_not_h1_vanishes
#print axioms frustratedDiamond5_euler
#print axioms frustratedDiamond5_not_h1_vanishes
#print axioms frustratedDiamond5_only_zero_global_section

end AlpLab.BitemporalSheafMorseSync
