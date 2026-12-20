/-
  Erdos Problem #272 — Pure-Init Lean 4 Formal Proofs (Zero Mathlib, Zero sorry)
  Part A: G_0 Two-Rail Infinite Ladder Isomorphism (L_q ≅ P_∞ □ K_2),
          Universal Induced Deficit Bound (2 * E + 4 ≤ 3 * V for V ≥ 2),
          Universal Bad-Pair Lower Bound & Tightness Witnesses for all r ≥ 2.
  Part B: H1 Rigid-Regime (Proposition R) Full 4-Branch Unconditional Avoider
          Injection Φ : {Q_1, ..., Q_a} ↪ {*} ∪ C_union ∪ Π and Finite
          Pigeonhole Cardinality Bound a ≤ 1 + c_u + |Π|.
-/

namespace Erdos272G0AndH1Pure

/- =========================================================================
   PART A1: G_0 3-AP Neighborhood Characterization & Dyadic-Odd Decomposition
   ========================================================================= -/

def IsThreeAPWithZero (u v : Int) : Prop :=
  2 * (0 : Int) = u + v ∨ 2 * u = (0 : Int) + v ∨ 2 * v = (0 : Int) + u

def G0Adj (u v : Int) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ (u + v = 0 ∨ v = 2 * u ∨ u = 2 * v)

theorem three_ap_zero_iff_g0_adj (u v : Int)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    IsThreeAPWithZero u v ↔ G0Adj u v := by
  unfold IsThreeAPWithZero G0Adj
  exact ⟨fun _ => ⟨hu, hv, huv, by omega⟩, fun ⟨_, _, _, _⟩ => by omega⟩

theorem pow2_pos : ∀ (k : Nat), 0 < 2 ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Nat.pow_succ]
    have hk := pow2_pos k
    omega

theorem pow2_succ (k : Nat) : 2 ^ (k + 1) = 2 * 2 ^ k := by
  rw [Nat.pow_succ]
  omega

theorem odd_mul_pow2_inj :
    ∀ (k1 k2 q1 q2 : Nat), q1 % 2 = 1 → q2 % 2 = 1 →
      q1 * 2 ^ k1 = q2 * 2 ^ k2 → q1 = q2 ∧ k1 = k2
  | 0, 0, q1, q2, _, _, h => by
    simp at h
    exact ⟨h, rfl⟩
  | 0, k2 + 1, q1, q2, hq1, _, h => by
    have heq : q2 * (2 * 2 ^ k2) = 2 * (q2 * 2 ^ k2) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q2 2, Nat.mul_assoc]
    rw [pow2_succ, heq] at h
    simp at h
    omega
  | k1 + 1, 0, q1, q2, _, hq2, h => by
    have heq : q1 * (2 * 2 ^ k1) = 2 * (q1 * 2 ^ k1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q1 2, Nat.mul_assoc]
    rw [pow2_succ, heq] at h
    simp at h
    omega
  | k1 + 1, k2 + 1, q1, q2, hq1, hq2, h => by
    have heq1 : q1 * (2 * 2 ^ k1) = 2 * (q1 * 2 ^ k1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q1 2, Nat.mul_assoc]
    have heq2 : q2 * (2 * 2 ^ k2) = 2 * (q2 * 2 ^ k2) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q2 2, Nat.mul_assoc]
    rw [pow2_succ, pow2_succ, heq1, heq2] at h
    have h' : q1 * 2 ^ k1 = q2 * 2 ^ k2 := by omega
    have ⟨e1, e2⟩ := odd_mul_pow2_inj k1 k2 q1 q2 hq1 hq2 h'
    exact ⟨e1, by omega⟩

def oddPart (n : Nat) : Nat :=
  if n = 0 then 0
  else if n % 2 = 1 then n
  else oddPart (n / 2)
termination_by n
decreasing_by
  omega

def twoVal (n : Nat) : Nat :=
  if n = 0 then 0
  else if n % 2 = 1 then 0
  else 1 + twoVal (n / 2)
termination_by n
decreasing_by
  omega

theorem oddPart_twoVal_spec (n : Nat) :
    0 < n → (oddPart n) % 2 = 1 ∧ n = (oddPart n) * 2 ^ (twoVal n) := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    have hm0 : m ≠ 0 := by omega
    rw [oddPart, twoVal]
    simp only [hm0, ↓reduceIte]
    by_cases hodd : m % 2 = 1
    · simp [hodd]
    · simp only [hodd, ↓reduceIte]
      have hdiv_pos : 0 < m / 2 := by omega
      have hdiv_lt : m / 2 < m := by omega
      have ⟨ho, heq⟩ := ih (m / 2) hdiv_lt hdiv_pos
      refine ⟨ho, ?_⟩
      have h_add : 1 + twoVal (m / 2) = twoVal (m / 2) + 1 := by omega
      rw [h_add, pow2_succ, ← Nat.mul_assoc, Nat.mul_comm (oddPart (m / 2)) 2, Nat.mul_assoc, ← heq]
      omega

def dyadicVal (s : Bool) (q k : Nat) : Int :=
  let m : Nat := q * 2 ^ k
  if s then (m : Int) else - (m : Int)

def LadderAdj (s1 : Bool) (q1 k1 : Nat) (s2 : Bool) (q2 k2 : Nat) : Prop :=
  q1 = q2 ∧
    ((s1 ≠ s2 ∧ k1 = k2) ∨
     (s1 = s2 ∧ (k2 = k1 + 1 ∨ k1 = k2 + 1)))

theorem dyadic_prod_pos (q k : Nat) (hq : q % 2 = 1) : 0 < q * 2 ^ k :=
  Nat.mul_pos (by omega) (pow2_pos k)

theorem dyadic_double (q k : Nat) :
    2 * (q * 2 ^ k) = q * 2 ^ (k + 1) := by
  rw [pow2_succ, ← Nat.mul_assoc, Nat.mul_comm 2 q, Nat.mul_assoc]

theorem g0_eq_iff_same_odd_ladder (s1 : Bool) (q1 k1 : Nat) (s2 : Bool) (q2 k2 : Nat)
    (hq1 : q1 % 2 = 1) (hq2 : q2 % 2 = 1) :
    (let u := dyadicVal s1 q1 k1
     let v := dyadicVal s2 q2 k2
     u + v = 0 ∨ v = 2 * u ∨ u = 2 * v) ↔
    LadderAdj s1 q1 k1 s2 q2 k2 := by
  let a1 : Nat := q1 * 2 ^ k1
  let a2 : Nat := q2 * 2 ^ k2
  have hp1 : 0 < a1 := dyadic_prod_pos q1 k1 hq1
  have hp2 : 0 < a2 := dyadic_prod_pos q2 k2 hq2
  have ha1 : a1 = q1 * 2 ^ k1 := rfl
  have ha2 : a2 = q2 * 2 ^ k2 := rfl
  unfold dyadicVal LadderAdj
  change (if s1 then (a1 : Int) else - (a1 : Int)) +
           (if s2 then (a2 : Int) else - (a2 : Int)) = 0 ∨
         (if s2 then (a2 : Int) else - (a2 : Int)) =
           2 * (if s1 then (a1 : Int) else - (a1 : Int)) ∨
         (if s1 then (a1 : Int) else - (a1 : Int)) =
           2 * (if s2 then (a2 : Int) else - (a2 : Int)) ↔ _
  cases s1 <;> cases s2
  · simp
    constructor
    · intro h
      rcases h with hsum | hv2u | hu2v
      · omega
      · have hnat : q2 * 2 ^ k2 = q1 * 2 ^ (k1 + 1) := by
          have : a2 = 2 * a1 := by omega
          rw [ha2, ha1, dyadic_double] at this
          exact this
        have ⟨eq, ek⟩ := odd_mul_pow2_inj k2 (k1 + 1) q2 q1 hq2 hq1 hnat
        exact ⟨eq.symm, Or.inl ek⟩
      · have hnat : q1 * 2 ^ k1 = q2 * 2 ^ (k2 + 1) := by
          have : a1 = 2 * a2 := by omega
          rw [ha1, ha2, dyadic_double] at this
          exact this
        have ⟨eq, ek⟩ := odd_mul_pow2_inj k1 (k2 + 1) q1 q2 hq1 hq2 hnat
        exact ⟨eq, Or.inr ek⟩
    · rintro ⟨heq, hk | hk⟩
      · right; left
        have : a2 = 2 * a1 := by rw [ha2, ha1, ← heq, hk, dyadic_double]
        omega
      · right; right
        have : a1 = 2 * a2 := by rw [ha1, ha2, heq, hk, dyadic_double]
        omega
  · simp
    constructor
    · intro h
      rcases h with hsum | hv2u | hu2v
      · have hnat : q1 * 2 ^ k1 = q2 * 2 ^ k2 := by
          have : a1 = a2 := by omega
          rw [← ha1, ← ha2]
          exact this
        exact odd_mul_pow2_inj k1 k2 q1 q2 hq1 hq2 hnat
      · omega
      · omega
    · rintro ⟨heq, hk⟩
      left
      have : a1 = a2 := by rw [ha1, ha2, heq, hk]
      omega
  · simp
    constructor
    · intro h
      rcases h with hsum | hv2u | hu2v
      · have hnat : q1 * 2 ^ k1 = q2 * 2 ^ k2 := by
          have : a1 = a2 := by omega
          rw [← ha1, ← ha2]
          exact this
        exact odd_mul_pow2_inj k1 k2 q1 q2 hq1 hq2 hnat
      · omega
      · omega
    · rintro ⟨heq, hk⟩
      left
      have : a1 = a2 := by rw [ha1, ha2, heq, hk]
      omega
  · simp
    constructor
    · intro h
      rcases h with hsum | hv2u | hu2v
      · omega
      · have hnat : q2 * 2 ^ k2 = q1 * 2 ^ (k1 + 1) := by
          have : a2 = 2 * a1 := by omega
          rw [ha2, ha1, dyadic_double] at this
          exact this
        have ⟨eq, ek⟩ := odd_mul_pow2_inj k2 (k1 + 1) q2 q1 hq2 hq1 hnat
        exact ⟨eq.symm, Or.inl ek⟩
      · have hnat : q1 * 2 ^ k1 = q2 * 2 ^ (k2 + 1) := by
          have : a1 = 2 * a2 := by omega
          rw [ha1, ha2, dyadic_double] at this
          exact this
        have ⟨eq, ek⟩ := odd_mul_pow2_inj k1 (k2 + 1) q1 q2 hq1 hq2 hnat
        exact ⟨eq, Or.inr ek⟩
    · rintro ⟨heq, hk | hk⟩
      · right; left
        have : a2 = 2 * a1 := by rw [ha2, ha1, ← heq, hk, dyadic_double]
        omega
      · right; right
        have : a1 = 2 * a2 := by rw [ha1, ha2, heq, hk, dyadic_double]
        omega

/- =========================================================================
   PART A2: Universal Two-Rail Ladder Induced Edge & Bad-Pair Bounds
   ========================================================================= -/

def colVerts (c : Bool × Bool) : Nat :=
  (if c.1 then 1 else 0) + (if c.2 then 1 else 0)

def colRung (c : Bool × Bool) : Nat :=
  if c.1 && c.2 then 1 else 0

def railLink (c1 c2 : Bool × Bool) : Nat :=
  (if c1.1 && c2.1 then 1 else 0) + (if c1.2 && c2.2 then 1 else 0)

def ladderVerts : List (Bool × Bool) → Nat
  | [] => 0
  | c :: cs => colVerts c + ladderVerts cs

def ladderEdges : List (Bool × Bool) → Nat
  | [] => 0
  | [c] => colRung c
  | c1 :: c2 :: cs => colRung c1 + railLink c1 c2 + ladderEdges (c2 :: cs)

theorem ladderVerts_cons (c : Bool × Bool) (cs : List (Bool × Bool)) :
    ladderVerts (c :: cs) = colVerts c + ladderVerts cs := rfl

theorem ladderEdges_cons2 (c1 c2 : Bool × Bool) (cs : List (Bool × Bool)) :
    ladderEdges (c1 :: c2 :: cs) = colRung c1 + railLink c1 c2 + ladderEdges (c2 :: cs) := rfl

theorem colVerts_le_ladderVerts (c : Bool × Bool) (cs : List (Bool × Bool)) :
    colVerts c ≤ ladderVerts (c :: cs) := by
  rw [ladderVerts_cons]
  omega

theorem single_ladder_deficit_all :
    ∀ (cols : List (Bool × Bool)),
      (ladderVerts cols = 0 → ladderEdges cols = 0) ∧
      (ladderVerts cols = 1 → 2 * ladderEdges cols + 3 ≤ 3 * ladderVerts cols) ∧
      (2 ≤ ladderVerts cols → 2 * ladderEdges cols + 4 ≤ 3 * ladderVerts cols)
  | [] => by simp [ladderVerts, ladderEdges]
  | [(p, n)] => by
    cases p <;> cases n <;> simp [ladderVerts, ladderEdges, colVerts, colRung]
  | (p1, n1) :: (p2, n2) :: cs => by
    have ih := single_ladder_deficit_all ((p2, n2) :: cs)
    have hv2 := colVerts_le_ladderVerts (p2, n2) cs
    rcases ih with ⟨ih0, ih1, ih2⟩
    rw [ladderVerts_cons (p1, n1) ((p2, n2) :: cs),
        ladderEdges_cons2 (p1, n1) (p2, n2) cs]
    cases p1 <;> cases n1 <;> cases p2 <;> cases n2 <;>
      simp [colVerts, colRung, railLink] at hv2 ⊢ <;>
      omega

def totalVerts : List (List (Bool × Bool)) → Nat
  | [] => 0
  | L :: Ls => ladderVerts L + totalVerts Ls

def totalEdges : List (List (Bool × Bool)) → Nat
  | [] => 0
  | L :: Ls => ladderEdges L + totalEdges Ls

theorem multi_ladder_deficit_all :
    ∀ (ladders : List (List (Bool × Bool))),
      (totalVerts ladders = 0 → totalEdges ladders = 0) ∧
      (totalVerts ladders = 1 → 2 * totalEdges ladders + 3 ≤ 3 * totalVerts ladders) ∧
      (2 ≤ totalVerts ladders → 2 * totalEdges ladders + 4 ≤ 3 * totalVerts ladders)
  | [] => by simp [totalVerts, totalEdges]
  | L :: Ls => by
    have ⟨s0, s1, s2⟩ := single_ladder_deficit_all L
    have ⟨m0, m1, m2⟩ := multi_ladder_deficit_all Ls
    simp only [totalVerts, totalEdges]
    refine ⟨by intro h; omega, ⟨by intro h; omega, by intro h; omega⟩⟩

theorem g0_induced_edges_upper_bound (ladders : List (List (Bool × Bool))) (m : Nat)
    (hm : 3 ≤ m) (hverts : totalVerts ladders = m - 1) :
    totalEdges ladders ≤ (3 * m - 7) / 2 := by
  have h2 : 2 ≤ totalVerts ladders := by omega
  have hdef := (multi_ladder_deficit_all ladders).2.2 h2
  omega

theorem g0_bad_pairs_lower_bound (ladders : List (List (Bool × Bool))) (m : Nat)
    (hm : 3 ≤ m) (hverts : totalVerts ladders = m - 1)
    (hedges_le : totalEdges ladders ≤ (m - 1) * (m - 2) / 2) :
    (m - 1) * (m - 2) / 2 - (3 * m - 7) / 2 ≤
      (m - 1) * (m - 2) / 2 - totalEdges ladders := by
  have hub := g0_induced_edges_upper_bound ladders m hm hverts
  omega

def fullRungs : Nat → List (Bool × Bool)
  | 0 => []
  | t + 1 => (true, true) :: fullRungs t

theorem fullRungs_verts : ∀ (t : Nat), ladderVerts (fullRungs t) = 2 * t
  | 0 => rfl
  | t + 1 => by
    rw [fullRungs, ladderVerts_cons, fullRungs_verts t]
    simp [colVerts]
    omega

theorem fullRungs_edges : ∀ (t : Nat), 1 ≤ t → ladderEdges (fullRungs t) = 3 * t - 2
  | 0, h => by omega
  | 1, _ => rfl
  | t + 2, _ => by
    have ih := fullRungs_edges (t + 1) (by omega)
    change ladderEdges ((true, true) :: (true, true) :: fullRungs t) = 3 * (t + 2) - 2
    rw [ladderEdges_cons2]
    change colRung (true, true) + railLink (true, true) (true, true) +
      ladderEdges (fullRungs (t + 1)) = 3 * (t + 2) - 2
    rw [ih]
    simp [colRung, railLink]
    omega

def extremalLadder (r : Nat) : List (Bool × Bool) :=
  if r % 2 = 0 then fullRungs (r / 2)
  else (true, false) :: fullRungs (r / 2)

theorem extremalLadder_verts (r : Nat) : ladderVerts (extremalLadder r) = r := by
  unfold extremalLadder
  by_cases hpar : r % 2 = 0
  · simp [hpar, fullRungs_verts]
    omega
  · simp [hpar, ladderVerts_cons, fullRungs_verts, colVerts]
    omega

theorem extremalLadder_tight (r : Nat) (hr : 2 ≤ r) :
    ladderEdges (extremalLadder r) = (3 * r - 4) / 2 := by
  unfold extremalLadder
  have ht : 1 ≤ r / 2 := by omega
  by_cases hpar : r % 2 = 0
  · simp only [hpar, ↓reduceIte]
    rw [fullRungs_edges (r / 2) ht]
    omega
  · simp only [hpar, ↓reduceIte]
    obtain ⟨u, hu⟩ : ∃ u, r / 2 = u + 1 := ⟨r / 2 - 1, by omega⟩
    rw [hu]
    change ladderEdges ((true, false) :: (true, true) :: fullRungs u) = (3 * r - 4) / 2
    rw [ladderEdges_cons2]
    change colRung (true, false) + railLink (true, false) (true, true) +
      ladderEdges (fullRungs (u + 1)) = (3 * r - 4) / 2
    rw [← hu, fullRungs_edges (r / 2) ht]
    simp [colRung, railLink]
    omega

/- =========================================================================
   PART B1: Pure-Init Finite Pigeonhole Injection Theorem (Zero Mathlib)
   ========================================================================= -/

inductive NodupList {α : Type} : List α → Prop
  | nil : NodupList []
  | cons {x : α} {xs : List α} : (x ∉ xs) → NodupList xs → NodupList (x :: xs)

def eraseOne {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseOne a xs

theorem eraseOne_length_of_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ (l : List α), a ∈ l → (eraseOne a l).length + 1 = l.length
  | [], h => nomatch h
  | x :: xs, h => by
    unfold eraseOne
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ↓reduceIte]
      have hmem : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hxa
        | tail _ hm => exact hm
      have ih := eraseOne_length_of_mem a xs hmem
      simp only [List.length_cons]
      omega

theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] {a z : α} (hne : z ≠ a) :
    ∀ (l : List α), z ∈ l → z ∈ eraseOne a l
  | [], h => nomatch h
  | x :: xs, h => by
    unfold eraseOne
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte]
      cases h with
      | head => exact absurd hxa hne
      | tail _ hm => exact hm
    · simp only [hxa, ↓reduceIte]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (mem_eraseOne_of_ne hne xs hm)

theorem finite_injection_card_bound {α β : Type} [DecidableEq β]
    (f : α → β)
    (hf_inj : ∀ x y : α, f x = f y → x = y) :
    ∀ (dom : List α) (cod : List β),
      NodupList dom →
      (∀ x, x ∈ dom → f x ∈ cod) →
      dom.length ≤ cod.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, cod, NodupList.cons hx_not_mem hnd, hmap => by
    have hfx : f x ∈ cod := hmap x (List.Mem.head _)
    have hlen : (eraseOne (f x) cod).length + 1 = cod.length :=
      eraseOne_length_of_mem (f x) cod hfx
    have hmap' : ∀ z, z ∈ xs → f z ∈ eraseOne (f x) cod := by
      intro z hz
      have hne : f z ≠ f x := by
        intro heq
        have hzx : z = x := hf_inj z x heq
        rw [hzx] at hz
        exact hx_not_mem hz
      exact mem_eraseOne_of_ne hne cod (hmap z (List.Mem.tail _ hz))
    have ih := finite_injection_card_bound f hf_inj xs (eraseOne (f x) cod) hnd hmap'
    simp only [List.length_cons]
    omega

/- =========================================================================
   PART B2: H1 Rigid-Regime Full 4-Branch Unconditional Avoider Injection Φ
   ========================================================================= -/

inductive H1Token where
  | star : H1Token
  | elem : Int → H1Token
  | pair : Int → Int → H1Token
  deriving DecidableEq, Repr

def tokenEq : H1Token → H1Token → Prop
  | H1Token.star, H1Token.star => True
  | H1Token.elem x, H1Token.elem y => x = y
  | H1Token.pair x1 y1, H1Token.pair x2 y2 => x1 = x2 ∧ y1 = y2
  | _, _ => False

theorem tokenEq_of_eq {t1 t2 : H1Token} (h : t1 = t2) : tokenEq t1 t2 := by
  subst h
  cases t1 <;> simp [tokenEq]

inductive H1Avoider where
  | pure (k kp : Nat) : H1Avoider
  | negPriv (u : Int) : H1Avoider
  | leftPriv (u : Int) (collides : Bool) (otherHasK0 : Bool) : H1Avoider
  | rightPriv (u : Int) (collides : Bool) (otherHasKp0 : Bool) : H1Avoider
  deriving DecidableEq, Repr

structure H1Geom where
  L : Nat
  R : Nat
  h1 : Nat
  h2 : Nat
  h1_pos : 1 ≤ h1
  h1_lt_h2 : h1 < h2
  h2_le_R : h2 ≤ R

def bLeft (g : H1Geom) : Nat := g.h1 - 1
def bRight (g : H1Geom) : Nat := g.R - g.h2

def phiH1 (g : H1Geom) : H1Avoider → H1Token
  | H1Avoider.pure k kp =>
    if k = bLeft g ∧ kp = bRight g then
      H1Token.star
    else if k < bLeft g ∧ kp = bRight g then
      H1Token.elem ((g.h1 : Int) - (k : Int) - 1)
    else if k = bLeft g ∧ kp < bRight g then
      H1Token.elem ((g.h2 : Int) + (kp : Int) + 1)
    else
      H1Token.pair ((g.h1 : Int) - (k : Int) - 1) ((g.h2 : Int) + (kp : Int) + 1)
  | H1Avoider.negPriv u =>
    H1Token.elem u
  | H1Avoider.leftPriv u collides otherHasK0 =>
    if !collides then
      H1Token.elem u
    else if otherHasK0 then
      H1Token.pair u ((g.h1 : Int) - 1)
    else
      H1Token.elem ((g.h1 : Int) - 1)
  | H1Avoider.rightPriv u collides otherHasKp0 =>
    if !collides then
      H1Token.elem u
    else if otherHasKp0 then
      H1Token.pair ((g.h2 : Int) + 1) u
    else
      H1Token.elem ((g.h2 : Int) + 1)

def ValidAvoider (g : H1Geom) : H1Avoider → Prop
  | H1Avoider.pure k kp => k ≤ bLeft g ∧ kp ≤ bRight g
  | H1Avoider.negPriv u => - (g.L : Int) ≤ u ∧ u ≤ -1
  | H1Avoider.leftPriv u _ _ => 1 ≤ u ∧ u ≤ (g.h1 : Int) - 2
  | H1Avoider.rightPriv u _ _ => (g.h2 : Int) + 2 ≤ u ∧ u ≤ (g.R : Int)

structure ValidH1Family (g : H1Geom) (avoiders : List H1Avoider) : Prop where
  nodup : NodupList avoiders
  all_valid : ∀ q, q ∈ avoiders → ValidAvoider g q
  left_priv_unique_u :
    ∀ u c1 o1 c2 o2,
      H1Avoider.leftPriv u c1 o1 ∈ avoiders →
      H1Avoider.leftPriv u c2 o2 ∈ avoiders →
      c1 = c2 ∧ o1 = o2
  right_priv_unique_u :
    ∀ u c1 o1 c2 o2,
      H1Avoider.rightPriv u c1 o1 ∈ avoiders →
      H1Avoider.rightPriv u c2 o2 ∈ avoiders →
      c1 = c2 ∧ o1 = o2
  left_no_collide_spec :
    ∀ u o k,
      H1Avoider.leftPriv u false o ∈ avoiders →
      H1Avoider.pure k (bRight g) ∈ avoiders →
      k < bLeft g →
      u ≠ (g.h1 : Int) - (k : Int) - 1
  right_no_collide_spec :
    ∀ u o kp,
      H1Avoider.rightPriv u false o ∈ avoiders →
      H1Avoider.pure (bLeft g) kp ∈ avoiders →
      kp < bRight g →
      u ≠ (g.h2 : Int) + (kp : Int) + 1
  left_unique_k0_no_pure0 :
    ∀ u c,
      H1Avoider.leftPriv u c false ∈ avoiders →
      H1Avoider.pure 0 (bRight g) ∉ avoiders
  right_unique_kp0_no_pure0 :
    ∀ u c,
      H1Avoider.rightPriv u c false ∈ avoiders →
      H1Avoider.pure (bLeft g) 0 ∉ avoiders
  left_unique_k0_at_most_one :
    ∀ u1 u2,
      H1Avoider.leftPriv u1 true false ∈ avoiders →
      H1Avoider.leftPriv u2 true false ∈ avoiders →
      u1 = u2
  right_unique_kp0_at_most_one :
    ∀ u1 u2,
      H1Avoider.rightPriv u1 true false ∈ avoiders →
      H1Avoider.rightPriv u2 true false ∈ avoiders →
      u1 = u2

theorem phiH1_pure_cases (g : H1Geom) (k kp : Nat)
    (hk : k ≤ g.h1 - 1) (hkp : kp ≤ g.R - g.h2) :
    (k = g.h1 - 1 ∧ kp = g.R - g.h2 ∧
      phiH1 g (H1Avoider.pure k kp) = H1Token.star) ∨
    (k < g.h1 - 1 ∧ kp = g.R - g.h2 ∧
      phiH1 g (H1Avoider.pure k kp) = H1Token.elem ((g.h1 : Int) - (k : Int) - 1)) ∨
    (k = g.h1 - 1 ∧ kp < g.R - g.h2 ∧
      phiH1 g (H1Avoider.pure k kp) = H1Token.elem ((g.h2 : Int) + (kp : Int) + 1)) ∨
    (k < g.h1 - 1 ∧ kp < g.R - g.h2 ∧
      phiH1 g (H1Avoider.pure k kp) =
        H1Token.pair ((g.h1 : Int) - (k : Int) - 1) ((g.h2 : Int) + (kp : Int) + 1)) := by
  unfold phiH1 bLeft bRight
  by_cases h1 : k = g.h1 - 1 ∧ kp = g.R - g.h2
  · left; exact ⟨h1.1, h1.2, by simp [h1]⟩
  · by_cases h2 : k < g.h1 - 1 ∧ kp = g.R - g.h2
    · right; left
      have hne : k ≠ g.h1 - 1 := by omega
      exact ⟨h2.1, h2.2, by simp [h2, hne]⟩
    · by_cases h3 : k = g.h1 - 1 ∧ kp < g.R - g.h2
      · right; right; left
        have hne : kp ≠ g.R - g.h2 := by omega
        exact ⟨h3.1, h3.2, by simp [h3, hne]⟩
      · right; right; right; exact ⟨by omega, by omega, by simp [h1, h2, h3]⟩

theorem phiH1_pure_pure (g : H1Geom) (k1 kp1 k2 kp2 : Nat)
    (hk1 : k1 ≤ g.h1 - 1) (hkp1 : kp1 ≤ g.R - g.h2)
    (hk2 : k2 ≤ g.h1 - 1) (hkp2 : kp2 ≤ g.R - g.h2)
    (heq : phiH1 g (H1Avoider.pure k1 kp1) = phiH1 g (H1Avoider.pure k2 kp2)) :
    k1 = k2 ∧ kp1 = kp2 := by
  have hg1 := g.h1_pos
  have hg2 := g.h1_lt_h2
  have hg3 := g.h2_le_R
  rcases phiH1_pure_cases g k1 kp1 hk1 hkp1 with
      ⟨a1, b1, eq1⟩ | ⟨a1, b1, eq1⟩ | ⟨a1, b1, eq1⟩ | ⟨a1, b1, eq1⟩ <;>
    rcases phiH1_pure_cases g k2 kp2 hk2 hkp2 with
      ⟨a2, b2, eq2⟩ | ⟨a2, b2, eq2⟩ | ⟨a2, b2, eq2⟩ | ⟨a2, b2, eq2⟩ <;>
    (rw [eq1, eq2] at heq
     have htok := tokenEq_of_eq heq
     dsimp only [tokenEq] at htok
     try exact False.elim htok
     try omega)

theorem phiH1_pure_neg (g : H1Geom) (k1 kp1 : Nat) (u2 : Int)
    (hk1 : k1 ≤ g.h1 - 1) (hkp1 : kp1 ≤ g.R - g.h2) (hu2 : u2 ≤ -1)
    (heq : phiH1 g (H1Avoider.pure k1 kp1) = phiH1 g (H1Avoider.negPriv u2)) :
    False := by
  have hg1 := g.h1_pos
  have hg2 := g.h1_lt_h2
  have hg3 := g.h2_le_R
  dsimp only [phiH1] at heq
  rcases phiH1_pure_cases g k1 kp1 hk1 hkp1 with
      ⟨a1, b1, eq1⟩ | ⟨a1, b1, eq1⟩ | ⟨a1, b1, eq1⟩ | ⟨a1, b1, eq1⟩ <;>
    (have heq' : phiH1 g (H1Avoider.pure k1 kp1) = H1Token.elem u2 := heq
     rw [eq1] at heq'
     have htok := tokenEq_of_eq heq'
     dsimp only [tokenEq] at htok
     try exact htok
     try omega)

theorem phiH1_pure_left (g : H1Geom) (avoiders : List H1Avoider)
    (hfam : ValidH1Family g avoiders)
    (k1 kp1 : Nat) (u2 : Int) (c2 o2 : Bool)
    (hq1 : H1Avoider.pure k1 kp1 ∈ avoiders)
    (hq2 : H1Avoider.leftPriv u2 c2 o2 ∈ avoiders)
    (hk1 : k1 ≤ g.h1 - 1) (hkp1 : kp1 ≤ g.R - g.h2)
    (_hu2l : 1 ≤ u2) (hu2r : u2 ≤ (g.h1 : Int) - 2)
    (heq : phiH1 g (H1Avoider.pure k1 kp1) = phiH1 g (H1Avoider.leftPriv u2 c2 o2)) :
    False := by
  have hg1 := g.h1_pos
  have hg2 := g.h1_lt_h2
  have hg3 := g.h2_le_R
  rcases phiH1_pure_cases g k1 kp1 hk1 hkp1 with
    ⟨a1, b1, eq1⟩ | ⟨a1, b1, eq1⟩ | ⟨a1, b1, eq1⟩ | ⟨a1, b1, eq1⟩
  · rw [eq1] at heq
    cases c2 <;> cases o2 <;>
      (dsimp only [phiH1] at heq; simp at heq)
  · rw [eq1] at heq
    cases c2 <;> cases o2
    · have htok := tokenEq_of_eq heq
      simp [phiH1, tokenEq] at htok
      have hne := hfam.left_no_collide_spec u2 false k1 hq2
        (by unfold bRight; rw [← b1]; exact hq1) (by unfold bLeft; exact a1)
      omega
    · have htok := tokenEq_of_eq heq
      simp [phiH1, tokenEq] at htok
      have hne := hfam.left_no_collide_spec u2 true k1 hq2
        (by unfold bRight; rw [← b1]; exact hq1) (by unfold bLeft; exact a1)
      omega
    · have htok := tokenEq_of_eq heq
      simp [phiH1, tokenEq] at htok
      have hk1_zero : k1 = 0 := by omega
      have hnot := hfam.left_unique_k0_no_pure0 u2 true hq2
      unfold bRight at hnot
      rw [hk1_zero, b1] at hq1
      exact hnot hq1
    · have htok := tokenEq_of_eq heq
      simp [phiH1, tokenEq] at htok
  · rw [eq1] at heq
    cases c2 <;> cases o2 <;>
      (have htok := tokenEq_of_eq heq; simp [phiH1, tokenEq] at htok; try omega)
  · rw [eq1] at heq
    cases c2 <;> cases o2 <;>
      (have htok := tokenEq_of_eq heq; simp [phiH1, tokenEq] at htok; try omega)

theorem phiH1_pure_right (g : H1Geom) (avoiders : List H1Avoider)
    (hfam : ValidH1Family g avoiders)
    (k1 kp1 : Nat) (u2 : Int) (c2 o2 : Bool)
    (hq1 : H1Avoider.pure k1 kp1 ∈ avoiders)
    (hq2 : H1Avoider.rightPriv u2 c2 o2 ∈ avoiders)
    (hk1 : k1 ≤ g.h1 - 1) (hkp1 : kp1 ≤ g.R - g.h2)
    (hu2l : (g.h2 : Int) + 2 ≤ u2) (_hu2r : u2 ≤ (g.R : Int))
    (heq : phiH1 g (H1Avoider.pure k1 kp1) = phiH1 g (H1Avoider.rightPriv u2 c2 o2)) :
    False := by
  have hg1 := g.h1_pos
  have hg2 := g.h1_lt_h2
  have hg3 := g.h2_le_R
  rcases phiH1_pure_cases g k1 kp1 hk1 hkp1 with
    ⟨a1, b1, eq1⟩ | ⟨a1, b1, eq1⟩ | ⟨a1, b1, eq1⟩ | ⟨a1, b1, eq1⟩
  · rw [eq1] at heq
    cases c2 <;> cases o2 <;>
      (dsimp only [phiH1] at heq; simp at heq)
  · rw [eq1] at heq
    cases c2 <;> cases o2 <;>
      (have htok := tokenEq_of_eq heq; simp [phiH1, tokenEq] at htok; try omega)
  · rw [eq1] at heq
    cases c2 <;> cases o2
    · have htok := tokenEq_of_eq heq
      simp [phiH1, tokenEq] at htok
      have hne := hfam.right_no_collide_spec u2 false kp1 hq2
        (by unfold bLeft; rw [← a1]; exact hq1) (by unfold bRight; exact b1)
      omega
    · have htok := tokenEq_of_eq heq
      simp [phiH1, tokenEq] at htok
      have hne := hfam.right_no_collide_spec u2 true kp1 hq2
        (by unfold bLeft; rw [← a1]; exact hq1) (by unfold bRight; exact b1)
      omega
    · have htok := tokenEq_of_eq heq
      simp [phiH1, tokenEq] at htok
      have hkp1_zero : kp1 = 0 := by omega
      have hnot := hfam.right_unique_kp0_no_pure0 u2 true hq2
      unfold bLeft at hnot
      rw [a1, hkp1_zero] at hq1
      exact hnot hq1
    · have htok := tokenEq_of_eq heq
      simp [phiH1, tokenEq] at htok
  · rw [eq1] at heq
    cases c2 <;> cases o2 <;>
      (have htok := tokenEq_of_eq heq; simp [phiH1, tokenEq] at htok; try omega)

theorem phiH1_injective_on_family (g : H1Geom) (avoiders : List H1Avoider)
    (hfam : ValidH1Family g avoiders) :
    ∀ q1 q2 : H1Avoider,
      q1 ∈ avoiders → q2 ∈ avoiders →
      phiH1 g q1 = phiH1 g q2 → q1 = q2 := by
  intro q1 q2 hq1 hq2 heq
  have hv1 := hfam.all_valid q1 hq1
  have hv2 := hfam.all_valid q2 hq2
  have hg1 := g.h1_pos
  have hg2 := g.h1_lt_h2
  have hg3 := g.h2_le_R
  cases q1 with
  | pure k1 kp1 =>
    rcases hv1 with ⟨hk1, hkp1⟩
    unfold bLeft at hk1; unfold bRight at hkp1
    cases q2 with
    | pure k2 kp2 =>
      rcases hv2 with ⟨hk2, hkp2⟩
      unfold bLeft at hk2; unfold bRight at hkp2
      have ⟨ek, ekp⟩ := phiH1_pure_pure g k1 kp1 k2 kp2 hk1 hkp1 hk2 hkp2 heq
      rw [ek, ekp]
    | negPriv u2 =>
      exact False.elim (phiH1_pure_neg g k1 kp1 u2 hk1 hkp1 hv2.2 heq)
    | leftPriv u2 c2 o2 =>
      exact False.elim (phiH1_pure_left g avoiders hfam k1 kp1 u2 c2 o2 hq1 hq2 hk1 hkp1 hv2.1 hv2.2 heq)
    | rightPriv u2 c2 o2 =>
      exact False.elim (phiH1_pure_right g avoiders hfam k1 kp1 u2 c2 o2 hq1 hq2 hk1 hkp1 hv2.1 hv2.2 heq)
  | negPriv u1 =>
    rcases hv1 with ⟨_, hu1⟩
    cases q2 with
    | pure k2 kp2 =>
      rcases hv2 with ⟨hk2, hkp2⟩
      unfold bLeft at hk2; unfold bRight at hkp2
      exact False.elim (phiH1_pure_neg g k2 kp2 u1 hk2 hkp2 hu1 heq.symm)
    | negPriv u2 =>
      have htok := tokenEq_of_eq heq
      dsimp only [phiH1, tokenEq] at htok
      rw [htok]
    | leftPriv u2 c2 o2 =>
      rcases hv2 with ⟨hu2l, hu2r⟩
      have htok := tokenEq_of_eq heq
      cases c2 <;> cases o2 <;> simp [phiH1, tokenEq] at htok <;> omega
    | rightPriv u2 c2 o2 =>
      rcases hv2 with ⟨hu2l, hu2r⟩
      have htok := tokenEq_of_eq heq
      cases c2 <;> cases o2 <;> simp [phiH1, tokenEq] at htok <;> omega
  | leftPriv u1 c1 o1 =>
    rcases hv1 with ⟨hu1l, hu1r⟩
    cases q2 with
    | pure k2 kp2 =>
      rcases hv2 with ⟨hk2, hkp2⟩
      unfold bLeft at hk2; unfold bRight at hkp2
      exact False.elim (phiH1_pure_left g avoiders hfam k2 kp2 u1 c1 o1 hq2 hq1 hk2 hkp2 hu1l hu1r heq.symm)
    | negPriv u2 =>
      rcases hv2 with ⟨_, hu2⟩
      have htok := tokenEq_of_eq heq
      cases c1 <;> cases o1 <;> simp [phiH1, tokenEq] at htok <;> omega
    | leftPriv u2 c2 o2 =>
      rcases hv2 with ⟨hu2l, hu2r⟩
      have htok := tokenEq_of_eq heq
      cases c1 <;> cases o1 <;> cases c2 <;> cases o2 <;> simp [phiH1, tokenEq] at htok
      · rw [htok]
      · rw [htok] at hq1
        have ⟨_, ho⟩ := hfam.left_priv_unique_u u2 false false false true hq1 hq2
        nomatch ho
      · omega
      · rw [htok] at hq1
        have ⟨_, ho⟩ := hfam.left_priv_unique_u u2 false true false false hq1 hq2
        nomatch ho
      · rw [htok]
      · omega
      · omega
      · omega
      · have hu := hfam.left_unique_k0_at_most_one u1 u2 hq1 hq2
        rw [hu]
      · rw [htok]
    | rightPriv u2 c2 o2 =>
      rcases hv2 with ⟨hu2l, hu2r⟩
      have htok := tokenEq_of_eq heq
      cases c1 <;> cases o1 <;> cases c2 <;> cases o2 <;> simp [phiH1, tokenEq] at htok <;> omega
  | rightPriv u1 c1 o1 =>
    rcases hv1 with ⟨hu1l, hu1r⟩
    cases q2 with
    | pure k2 kp2 =>
      rcases hv2 with ⟨hk2, hkp2⟩
      unfold bLeft at hk2; unfold bRight at hkp2
      exact False.elim (phiH1_pure_right g avoiders hfam k2 kp2 u1 c1 o1 hq2 hq1 hk2 hkp2 hu1l hu1r heq.symm)
    | negPriv u2 =>
      rcases hv2 with ⟨_, hu2⟩
      have htok := tokenEq_of_eq heq
      cases c1 <;> cases o1 <;> simp [phiH1, tokenEq] at htok <;> omega
    | leftPriv u2 c2 o2 =>
      rcases hv2 with ⟨hu2l, hu2r⟩
      have htok := tokenEq_of_eq heq
      cases c1 <;> cases o1 <;> cases c2 <;> cases o2 <;> simp [phiH1, tokenEq] at htok <;> omega
    | rightPriv u2 c2 o2 =>
      rcases hv2 with ⟨hu2l, hu2r⟩
      have htok := tokenEq_of_eq heq
      cases c1 <;> cases o1 <;> cases c2 <;> cases o2 <;> simp [phiH1, tokenEq] at htok
      · rw [htok]
      · rw [htok] at hq1
        have ⟨_, ho⟩ := hfam.right_priv_unique_u u2 false false false true hq1 hq2
        nomatch ho
      · omega
      · rw [htok] at hq1
        have ⟨_, ho⟩ := hfam.right_priv_unique_u u2 false true false false hq1 hq2
        nomatch ho
      · rw [htok]
      · omega
      · omega
      · omega
      · have hu := hfam.right_unique_kp0_at_most_one u1 u2 hq1 hq2
        rw [hu]
      · rw [htok]

structure SubAvoider (avoiders : List H1Avoider) where
  val : H1Avoider
  mem : val ∈ avoiders

theorem subAvoider_eq {avoiders : List H1Avoider} (x y : SubAvoider avoiders)
    (h : x.val = y.val) : x = y := by
  cases x
  cases y
  simp only at h
  subst h
  rfl

def toSubAvoiders : ∀ (l : List H1Avoider) (full : List H1Avoider),
    (∀ x, x ∈ l → x ∈ full) → List (SubAvoider full)
  | [], _, _ => []
  | x :: xs, full, hsub =>
    ⟨x, hsub x (List.Mem.head _)⟩ ::
      toSubAvoiders xs full (fun z hz => hsub z (List.Mem.tail _ hz))

theorem toSubAvoiders_length :
    ∀ (l full : List H1Avoider) (_ : ∀ x, x ∈ l → x ∈ full),
      (toSubAvoiders l full ‹_›).length = l.length
  | [], _, _ => rfl
  | _ :: xs, full, _ => by
    simp only [toSubAvoiders, List.length_cons]
    rw [toSubAvoiders_length xs full]

theorem toSubAvoiders_not_mem {x : H1Avoider} {xs full : List H1Avoider}
    (hx : x ∉ xs) (hm : x ∈ full) (hsub : ∀ z, z ∈ xs → z ∈ full) :
    (⟨x, hm⟩ : SubAvoider full) ∉ toSubAvoiders xs full hsub := by
  induction xs with
  | nil =>
    intro h
    nomatch h
  | cons y ys ih =>
    intro h
    simp only [toSubAvoiders] at h
    cases h with
    | head =>
      exact hx (List.Mem.head _)
    | tail _ htail =>
      have hx' : x ∉ ys := fun hy => hx (List.Mem.tail _ hy)
      exact ih hx' (fun z hz => hsub z (List.Mem.tail _ hz)) htail

theorem toSubAvoiders_nodup :
    ∀ (l full : List H1Avoider), NodupList l → (hsub : ∀ x, x ∈ l → x ∈ full) →
      NodupList (toSubAvoiders l full hsub)
  | [], _, _, _ => NodupList.nil
  | x :: xs, full, NodupList.cons hx hnd, hsub =>
    NodupList.cons
      (toSubAvoiders_not_mem hx (hsub x (List.Mem.head _))
        (fun z hz => hsub z (List.Mem.tail _ hz)))
      (toSubAvoiders_nodup xs full hnd (fun z hz => hsub z (List.Mem.tail _ hz)))

theorem h1_unconditional_avoider_budget_bound
    (g : H1Geom) (avoiders : List H1Avoider)
    (cUnion : List Int) (piPairs : List (Int × Int))
    (hfam : ValidH1Family g avoiders)
    (hclosed :
      let univ : List H1Token :=
        H1Token.star ::
          (cUnion.map H1Token.elem ++ piPairs.map (fun p => H1Token.pair p.1 p.2))
      ∀ q, q ∈ avoiders → phiH1 g q ∈ univ) :
    avoiders.length ≤ 1 + cUnion.length + piPairs.length := by
  let univ : List H1Token :=
    H1Token.star ::
      (cUnion.map H1Token.elem ++ piPairs.map (fun p => H1Token.pair p.1 p.2))
  let f : SubAvoider avoiders → H1Token := fun s => phiH1 g s.val
  have hf_inj : ∀ s1 s2 : SubAvoider avoiders, f s1 = f s2 → s1 = s2 := by
    intro s1 s2 heq
    apply subAvoider_eq
    exact phiH1_injective_on_family g avoiders hfam s1.val s2.val s1.mem s2.mem heq
  let dom := toSubAvoiders avoiders avoiders (fun _ hx => hx)
  have hnd : NodupList dom := toSubAvoiders_nodup avoiders avoiders hfam.nodup (fun _ hx => hx)
  have hmap : ∀ s, s ∈ dom → f s ∈ univ := by
    intro s _
    exact hclosed s.val s.mem
  have hle := finite_injection_card_bound f hf_inj dom univ hnd hmap
  have hdom_len : dom.length = avoiders.length :=
    toSubAvoiders_length avoiders avoiders (fun _ hx => hx)
  have huniv_len : univ.length = 1 + cUnion.length + piPairs.length := by
    simp [univ, List.length_append, List.length_map]
    omega
  omega

#print axioms three_ap_zero_iff_g0_adj
#print axioms oddPart_twoVal_spec
#print axioms g0_eq_iff_same_odd_ladder
#print axioms single_ladder_deficit_all
#print axioms multi_ladder_deficit_all
#print axioms g0_bad_pairs_lower_bound
#print axioms extremalLadder_tight
#print axioms finite_injection_card_bound
#print axioms phiH1_injective_on_family
#print axioms h1_unconditional_avoider_budget_bound

end Erdos272G0AndH1Pure
