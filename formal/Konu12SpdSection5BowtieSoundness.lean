/-!
# Konu12SpdSection5BowtieSoundness (Pure-Init Lean 4.36.0, 0 Mathlib)

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
Target: FLEX-202612051629-59ACEB / arXiv:2612.04968v1 Section 5 (Kuwahara & Sugano, 2026-12-03)

## Scope & Transparency Note
1. Part I (`twoBlock_cut_tree_loss_identity`, `crossedP5_core_offTree_partition`,
   `antiDiagonal_bowtie_selector_bound`, `section5_bowtie_algebraic_identity`,
   `section5_bowtie_universal_bound`, `section5_balanced_5x5_extension`) proves
   universal arithmetic and anti-diagonal selector bounds for all `m >= 4, n >= 6`
   (and `m = n = 5`) without finite table lookup tactics.
2. Part II (`unidirectional_coupled_preserves_wgsp`, `bowtie_mutual_coupled_individual_sp`,
   `bowtie_mutual_coupled_ir`) proves abstract game-theoretic preservation theorems over
   arbitrary preference domains and outcome types:
   - Unidirectional cross-block selection (`B1 -> B2` with a single WGSP rule in `B1`)
     inherits Weak Group Strategy-Proofness (WGSP), explaining why unidirectional selection
     cannot beat Theorem 3's `(m - 1)(n - 1)` bound.
   - Mutual cross-block selection (`B2 -> B1` and `B1 -> B2`) preserves individual
     strategy-proofness (SP) and individual rationality (IR) for every agent.
3. Part III (`m4_n6_sharp_14bp_witness_rfl`, `m4_n6_unidirectional_16bp_witness_rfl`,
   `m4_n6_wgsp_coalition_strict_gain_rfl`, `m4_n6_wgsp_unilateral_no_gain_rfl`) evaluates
   the executable `(m = 4, n = 6)` mechanism on concrete witness profiles by definitional
   kernel reduction (`rfl` only; finite witness evaluation is explicitly marked `_rfl`).
-/

namespace Konu12SpdSection5Bowtie

/-! ## Part I: Universal Combinatorial & Anti-Diagonal Selector Bounds -/

def thm3TreeBound (m n : Nat) : Nat := (m - 1) * (n - 1)
def sec5BowtieBound (m n : Nat) : Nat := (m - 1) * (n - 1) - 1

theorem twoBlock_cut_tree_loss_identity
    (m1 n1 m2 n2 : Nat)
    (hm1 : 1 ≤ m1) (hn1 : 1 ≤ n1) (hm2 : 1 ≤ m2) (hn2 : 1 ≤ n2) :
    m1 * n2 + m2 * n1 + (m1 - 1) * (n1 - 1) + (m2 - 1) * (n2 - 1)
      = (m1 + m2 - 1) * (n1 + n2 - 1) + 1 := by
  cases m1 with
  | zero => omega
  | succ a1 =>
    cases n1 with
    | zero => omega
    | succ b1 =>
      cases m2 with
      | zero => omega
      | succ a2 =>
        cases n2 with
        | zero => omega
        | succ b2 =>
          simp only [Nat.add_sub_cancel]
          have hL1 : (a1 + 1) * (b2 + 1) = a1 * b2 + a1 + b2 + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          have hL2 : (a2 + 1) * (b1 + 1) = a2 * b1 + a2 + b1 + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          have hR1 : a1 + 1 + (a2 + 1) - 1 = (a1 + a2) + 1 := by omega
          have hR2 : b1 + 1 + (b2 + 1) - 1 = (b1 + b2) + 1 := by omega
          rw [hR1, hR2, hL1, hL2]
          have hR3 : ((a1 + a2) + 1) * ((b1 + b2) + 1)
              = (a1 + a2) * (b1 + b2) + (a1 + a2) + (b1 + b2) + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          have hDist : (a1 + a2) * (b1 + b2)
              = a1 * b1 + a1 * b2 + a2 * b1 + a2 * b2 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          rw [hR3, hDist]
          omega

theorem crossedP5_core_offTree_partition
    (m2 n2 : Nat) (hm2 : 2 ≤ m2) (hn2 : 3 ≤ n2) :
    (m2 * n2 - 6) - ((m2 - 2) + (n2 - 3)) = (m2 - 1) * (n2 - 1) - 2 := by
  cases m2 with
  | zero => omega
  | succ m2' =>
    cases m2' with
    | zero => omega
    | succ a =>
      cases n2 with
      | zero => omega
      | succ n2' =>
        cases n2' with
        | zero => omega
        | succ n2'' =>
          cases n2'' with
          | zero => omega
          | succ b =>
            have h1 : (a + 2) * (b + 3) = a * b + 3 * a + 2 * b + 6 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
            have h2 : (a + 1) * (b + 2) = a * b + 2 * a + b + 2 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
            have hm : a + 2 - 1 = a + 1 := by omega
            have hn : b + 3 - 1 = b + 2 := by omega
            rw [hm, hn, h1, h2]
            omega

def tau2Sel {P1 : Type} (b11 : P1 → Nat) (p1 : P1) : Bool :=
  Nat.ble 1 (b11 p1)

def tau1Sel {P2 : Type} (b20 : P2 → Nat) (d2 : Nat) (p2 : P2) : Bool :=
  Nat.ble (d2 - 1) (b20 p2)

theorem antiDiagonal_bowtie_selector_bound
    {P1 P2 : Type}
    (b10 b11 : P1 → Nat) (b20 b21 : P2 → Nat) (d2 : Nat)
    (hd2 : 2 ≤ d2)
    (h1 : ∀ p1 : P1, b10 p1 ≤ 2 ∧ b11 p1 ≤ 2 ∧ (b10 p1 = 0 ∨ b11 p1 = 0))
    (h2 : ∀ p2 : P2, b20 p2 ≤ d2 ∧ b21 p2 ≤ d2 ∧ (b20 p2 ≤ d2 - 2 ∨ b21 p2 ≤ d2 - 2))
    (p1 : P1) (p2 : P2) :
    (if tau1Sel b20 d2 p2 then b11 p1 else b10 p1)
      + (if tau2Sel b11 p1 then b21 p2 else b20 p2) ≤ d2 := by
  have ⟨hb10, hb11, hor1⟩ := h1 p1
  have ⟨hb20, hb21, hor2⟩ := h2 p2
  unfold tau1Sel tau2Sel
  cases h_t1 : Nat.ble (d2 - 1) (b20 p2) with
  | false =>
    have ht1 : ¬ (d2 - 1 ≤ b20 p2) := by
      intro hle
      have hc : Nat.ble (d2 - 1) (b20 p2) = true := Nat.ble_eq.mpr hle
      rw [h_t1] at hc
      contradiction
    cases h_t2 : Nat.ble 1 (b11 p1) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    | true =>
      have ht2 : 1 ≤ b11 p1 := Nat.ble_eq.mp h_t2
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hor1 with h1z | h11z
      · omega
      · omega
  | true =>
    have ht1 : d2 - 1 ≤ b20 p2 := Nat.ble_eq.mp h_t1
    cases h_t2 : Nat.ble 1 (b11 p1) with
    | false =>
      have ht2 : ¬ (1 ≤ b11 p1) := by
        intro hle
        have hc : Nat.ble 1 (b11 p1) = true := Nat.ble_eq.mpr hle
        rw [h_t2] at hc
        contradiction
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    | true =>
      simp only [↓reduceIte]
      rcases hor2 with h20 | h21
      · omega
      · omega

theorem section5_bowtie_algebraic_identity
    (m n : Nat) (hm : 4 ≤ m) (hn : 6 ≤ n) :
    2 * (n - 3) + (m - 2) * 3 + (m - 3) * (n - 4) = sec5BowtieBound m n := by
  unfold sec5BowtieBound
  have hcut := twoBlock_cut_tree_loss_identity 2 3 (m - 2) (n - 3)
    (by omega) (by omega) (by omega) (by omega)
  have hm_sum : 2 + (m - 2) - 1 = m - 1 := by omega
  have hn_sum : 3 + (n - 3) - 1 = n - 1 := by omega
  have hm_sub : m - 2 - 1 = m - 3 := by omega
  have hn_sub : n - 3 - 1 = n - 4 := by omega
  rw [hm_sum, hn_sum, hm_sub, hn_sub] at hcut
  omega

theorem section5_bowtie_universal_bound
    {P1 P2 : Type}
    (m n : Nat) (hm : 4 ≤ m) (hn : 6 ≤ n)
    (b10 b11 : P1 → Nat) (b20 b21 : P2 → Nat)
    (crossBP : P1 → P2 → Nat)
    (hcross : ∀ p1 p2, crossBP p1 p2 ≤ 2 * (n - 3) + (m - 2) * 3)
    (h1 : ∀ p1 : P1, b10 p1 ≤ 2 ∧ b11 p1 ≤ 2 ∧ (b10 p1 = 0 ∨ b11 p1 = 0))
    (h2 : ∀ p2 : P2,
      b20 p2 ≤ (m - 3) * (n - 4) ∧
      b21 p2 ≤ (m - 3) * (n - 4) ∧
      (b20 p2 ≤ (m - 3) * (n - 4) - 2 ∨ b21 p2 ≤ (m - 3) * (n - 4) - 2))
    (p1 : P1) (p2 : P2) :
    crossBP p1 p2
      + (if tau1Sel b20 ((m - 3) * (n - 4)) p2 then b11 p1 else b10 p1)
      + (if tau2Sel b11 p1 then b21 p2 else b20 p2)
      ≤ sec5BowtieBound m n ∧ sec5BowtieBound m n < thm3TreeBound m n := by
  have hd2 : 2 ≤ (m - 3) * (n - 4) := by
    have ha : 1 ≤ m - 3 := by omega
    have hb : 2 ≤ n - 4 := by omega
    have hm_le : 1 * 2 ≤ (m - 3) * (n - 4) := Nat.mul_le_mul ha hb
    omega
  have hin := antiDiagonal_bowtie_selector_bound b10 b11 b20 b21 ((m - 3) * (n - 4)) hd2 h1 h2 p1 p2
  have hc := hcross p1 p2
  have hid := section5_bowtie_algebraic_identity m n hm hn
  unfold thm3TreeBound sec5BowtieBound at *
  have hpos : 1 ≤ (m - 1) * (n - 1) := by
    have hmul : 3 * 5 ≤ (m - 1) * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  omega

theorem section5_balanced_5x5_extension
    {P1 P2 : Type}
    (b10 b11 : P1 → Nat) (b20 b21 : P2 → Nat)
    (crossBP : P1 → P2 → Nat)
    (hcross : ∀ p1 p2, crossBP p1 p2 ≤ 13)
    (h1 : ∀ p1 : P1, b10 p1 ≤ 2 ∧ b11 p1 ≤ 2 ∧ (b10 p1 = 0 ∨ b11 p1 = 0))
    (h2 : ∀ p2 : P2, b20 p2 ≤ 2 ∧ b21 p2 ≤ 2 ∧ (b20 p2 = 0 ∨ b21 p2 = 0))
    (p1 : P1) (p2 : P2) :
    crossBP p1 p2
      + (if tau1Sel b20 2 p2 then b11 p1 else b10 p1)
      + (if tau2Sel b11 p1 then b21 p2 else b20 p2)
      ≤ sec5BowtieBound 5 5 ∧ sec5BowtieBound 5 5 < thm3TreeBound 5 5 := by
  have h2' : ∀ q : P2, b20 q ≤ 2 ∧ b21 q ≤ 2 ∧ (b20 q ≤ 2 - 2 ∨ b21 q ≤ 2 - 2) := by
    intro q
    have ⟨u, v, w⟩ := h2 q
    rcases w with hw0 | hw1
    · exact ⟨u, v, Or.inl (by omega)⟩
    · exact ⟨u, v, Or.inr (by omega)⟩
  have hin := antiDiagonal_bowtie_selector_bound b10 b11 b20 b21 2 (by omega) h1 h2' p1 p2
  have hc := hcross p1 p2
  unfold sec5BowtieBound thm3TreeBound
  omega

/-! ## Part II: Abstract Game-Theoretic Preservation Theorems -/

def IsWGSPBlock
    {I Out : Type} {R : I → Type}
    (StrictPref : (i : I) → R i → Out → Out → Prop)
    (phi : ((i : I) → R i) → Out) : Prop :=
  ∀ (p p' : (i : I) → R i) (C : I → Prop),
    (∃ i : I, C i) →
    (∀ i : I, ¬ C i → p' i = p i) →
    ¬ (∀ i : I, C i → StrictPref i (p i) (phi p') (phi p))

theorem unidirectional_coupled_preserves_wgsp
    {I1 I2 Out1 Out2 Sel : Type}
    {R1 : I1 → Type} {R2 : I2 → Type}
    (Pref1 : (i : I1) → R1 i → Out1 → Out1 → Prop)
    (Pref2 : (j : I2) → R2 j → Out2 → Out2 → Prop)
    (phi1 : ((i : I1) → R1 i) → Out1)
    (phi2 : Sel → ((j : I2) → R2 j) → Out2)
    (tau2 : ((i : I1) → R1 i) → Sel)
    (hwgsp1 : IsWGSPBlock Pref1 phi1)
    (hwgsp2 : ∀ s : Sel, IsWGSPBlock Pref2 (phi2 s))
    (p1 p1' : (i : I1) → R1 i)
    (p2 p2' : (j : I2) → R2 j)
    (C1 : I1 → Prop) (C2 : I2 → Prop)
    (hsplit : (∃ i : I1, C1 i) ∨ ((∀ i : I1, ¬ C1 i) ∧ (∃ j : I2, C2 j)))
    (hunch1 : ∀ i : I1, ¬ C1 i → p1' i = p1 i)
    (hunch2 : ∀ j : I2, ¬ C2 j → p2' j = p2 j) :
    ¬ ((∀ i : I1, C1 i → Pref1 i (p1 i) (phi1 p1') (phi1 p1)) ∧
       (∀ j : I2, C2 j → Pref2 j (p2 j) (phi2 (tau2 p1') p2') (phi2 (tau2 p1) p2))) := by
  intro ⟨hg1, hg2⟩
  rcases hsplit with hne1 | ⟨hempty1, hne2⟩
  · exact hwgsp1 p1 p1' C1 hne1 hunch1 hg1
  · have hp1eq : p1' = p1 := funext (fun i => hunch1 i (hempty1 i))
    rw [hp1eq] at hg2
    exact hwgsp2 (tau2 p1) p2 p2' C2 hne2 hunch2 hg2

def IsIndividuallySPBlock
    {I Out : Type} {R : I → Type}
    (StrictPref : (i : I) → R i → Out → Out → Prop)
    (phi : ((i : I) → R i) → Out) : Prop :=
  ∀ (p p' : (i : I) → R i) (i0 : I),
    (∀ i : I, i ≠ i0 → p' i = p i) →
    ¬ StrictPref i0 (p i0) (phi p') (phi p)

theorem bowtie_mutual_coupled_individual_sp
    {I1 I2 Out1 Out2 Sel1 Sel2 : Type}
    {R1 : I1 → Type} {R2 : I2 → Type}
    (Pref1 : (i : I1) → R1 i → Out1 → Out1 → Prop)
    (Pref2 : (j : I2) → R2 j → Out2 → Out2 → Prop)
    (phi1 : Sel1 → ((i : I1) → R1 i) → Out1)
    (phi2 : Sel2 → ((j : I2) → R2 j) → Out2)
    (tau1 : ((j : I2) → R2 j) → Sel1)
    (tau2 : ((i : I1) → R1 i) → Sel2)
    (hsp1 : ∀ s1 : Sel1, IsIndividuallySPBlock Pref1 (phi1 s1))
    (hsp2 : ∀ s2 : Sel2, IsIndividuallySPBlock Pref2 (phi2 s2)) :
    (∀ (p1 p1' : (i : I1) → R1 i) (p2 : (j : I2) → R2 j) (i0 : I1),
      (∀ i : I1, i ≠ i0 → p1' i = p1 i) →
      ¬ Pref1 i0 (p1 i0) (phi1 (tau1 p2) p1') (phi1 (tau1 p2) p1)) ∧
    (∀ (p1 : (i : I1) → R1 i) (p2 p2' : (j : I2) → R2 j) (j0 : I2),
      (∀ j : I2, j ≠ j0 → p2' j = p2 j) →
      ¬ Pref2 j0 (p2 j0) (phi2 (tau2 p1) p2') (phi2 (tau2 p1) p2)) := by
  exact ⟨
    fun p1 p1' p2 i0 h1 => hsp1 (tau1 p2) p1 p1' i0 h1,
    fun p1 p2 p2' j0 h2 => hsp2 (tau2 p1) p2 p2' j0 h2
  ⟩

theorem bowtie_mutual_coupled_ir
    {I1 I2 Out1 Out2 Sel1 Sel2 : Type}
    {R1 : I1 → Type} {R2 : I2 → Type}
    (IR1 : ((i : I1) → R1 i) → Out1 → Prop)
    (IR2 : ((j : I2) → R2 j) → Out2 → Prop)
    (phi1 : Sel1 → ((i : I1) → R1 i) → Out1)
    (phi2 : Sel2 → ((j : I2) → R2 j) → Out2)
    (tau1 : ((j : I2) → R2 j) → Sel1)
    (tau2 : ((i : I1) → R1 i) → Sel2)
    (hir1 : ∀ (s1 : Sel1) (p1 : (i : I1) → R1 i), IR1 p1 (phi1 s1 p1))
    (hir2 : ∀ (s2 : Sel2) (p2 : (j : I2) → R2 j), IR2 p2 (phi2 s2 p2))
    (p1 : (i : I1) → R1 i) (p2 : (j : I2) → R2 j) :
    IR1 p1 (phi1 (tau1 p2) p1) ∧ IR2 p2 (phi2 (tau2 p1) p2) :=
  ⟨hir1 (tau1 p2) p1, hir2 (tau2 p1) p2⟩

/-! ## Part III: Executable `(m = 4, n = 6)` Mechanism & Concrete `rfl` Witnesses -/

def listPos : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: xs, y =>
    if x == y then some 0
    else match listPos xs y with
      | none => none
      | some k => some (k + 1)

def accIn (pref : List Nat) (x : Nat) : Bool :=
  match listPos pref x with
  | some _ => true
  | none => false

def hasNat : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, y => if x == y then true else hasNat xs y

def firstIn : List Nat → List Nat → Option Nat
  | [], _ => none
  | x :: xs, cands => if hasNat cands x then some x else firstIn xs cands

def prefersTo (pref : List Nat) (cand : Nat) (cur : Option Nat) : Bool :=
  match listPos pref cand with
  | none => false
  | some rc =>
    match cur with
    | none => true
    | some m =>
      match listPos pref m with
      | none => true
      | some rm => Nat.blt rc rm

def runTree23
    (s0 s1 : Nat)
    (wp0 wp1 : List Nat)
    (fp0 fp1 fp2 : List Nat) : Option Nat × Option Nat :=
  let fAcc (f w : Nat) : Bool :=
    if f == 0 then accIn fp0 w
    else if f == 1 then accIn fp1 w
    else accIn fp2 w
  let onTree0 (f : Nat) : Bool := (f == 2) || (if f == 0 then s0 == 0 else s1 == 0)
  let onTree1 (f : Nat) : Bool := (f == 2) || (if f == 0 then s0 == 1 else s1 == 1)
  let valid0 := [0, 1, 2].filter (fun f => onTree0 f && accIn wp0 f && fAcc f 0)
  let valid1 := [0, 1, 2].filter (fun f => onTree1 f && accIn wp1 f && fAcc f 1)
  let best0 := firstIn wp0 valid0
  let best1 := firstIn wp1 valid1
  match best0, best1 with
  | some 2, some 2 =>
    if prefersTo fp2 0 (some 1) then
      (some 2, firstIn wp1 (valid1.filter (fun f => f != 2)))
    else
      (firstIn wp0 (valid0.filter (fun f => f != 2)), some 2)
  | _, _ => (best0, best1)

def firmPartner23 (wm : Option Nat × Option Nat) (f : Nat) : Option Nat :=
  if wm.1 == some f then some 0
  else if wm.2 == some f then some 1
  else none

def countBP23
    (wp0 wp1 : List Nat)
    (fp0 fp1 fp2 : List Nat)
    (wm : Option Nat × Option Nat) : Nat :=
  let getW (w : Nat) : List Nat × Option Nat :=
    if w == 0 then (wp0, wm.1) else (wp1, wm.2)
  let getF (f : Nat) : List Nat :=
    if f == 0 then fp0 else if f == 1 then fp1 else fp2
  let pairs := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]
  (pairs.filter (fun wf =>
    let (w, f) := wf
    let (wp, mw) := getW w
    let fp := getF f
    let mf := firmPartner23 wm f
    (mw != some f) && prefersTo wp f mw && prefersTo fp w mf)).length

structure Profile46 where
  wp0 : List Nat
  wp1 : List Nat
  wp2 : List Nat
  wp3 : List Nat
  fp0 : List Nat
  fp1 : List Nat
  fp2 : List Nat
  fp3 : List Nat
  fp4 : List Nat
  fp5 : List Nat

def restrictW (pref : List Nat) (offset : Nat) : List Nat :=
  (pref.filter (fun x => Nat.ble offset x && Nat.blt x (offset + 3))).map (fun x => x - offset)

def restrictF (pref : List Nat) (offset : Nat) : List Nat :=
  (pref.filter (fun x => Nat.ble offset x && Nat.blt x (offset + 2))).map (fun x => x - offset)

structure Matching4 where
  m0 : Option Nat
  m1 : Option Nat
  m2 : Option Nat
  m3 : Option Nat
  deriving DecidableEq, Repr

def getWMatch (M : Matching4) : Nat → Option Nat
  | 0 => M.m0
  | 1 => M.m1
  | 2 => M.m2
  | _ => M.m3

def getFMatch (M : Matching4) (f : Nat) : Option Nat :=
  if M.m0 == some f then some 0
  else if M.m1 == some f then some 1
  else if M.m2 == some f then some 2
  else if M.m3 == some f then some 3
  else none

def getWPref (P : Profile46) : Nat → List Nat
  | 0 => P.wp0
  | 1 => P.wp1
  | 2 => P.wp2
  | _ => P.wp3

def getFPref (P : Profile46) : Nat → List Nat
  | 0 => P.fp0
  | 1 => P.fp1
  | 2 => P.fp2
  | 3 => P.fp3
  | 4 => P.fp4
  | _ => P.fp5

def runBowtie46 (P : Profile46) : Matching4 × (Bool × Bool) :=
  let wp1_0 := restrictW P.wp0 0
  let wp1_1 := restrictW P.wp1 0
  let fp1_0 := restrictF P.fp0 0
  let fp1_1 := restrictF P.fp1 0
  let fp1_2 := restrictF P.fp2 0
  let wp2_0 := restrictW P.wp2 3
  let wp2_1 := restrictW P.wp3 3
  let fp2_0 := restrictF P.fp3 2
  let fp2_1 := restrictF P.fp4 2
  let fp2_2 := restrictF P.fp5 2
  let bp1_on_t1 := countBP23 wp1_0 wp1_1 fp1_0 fp1_1 fp1_2 (runTree23 1 0 wp1_0 wp1_1 fp1_0 fp1_1 fp1_2)
  let bp2_on_t0 := countBP23 wp2_0 wp2_1 fp2_0 fp2_1 fp2_2 (runTree23 0 1 wp2_0 wp2_1 fp2_0 fp2_1 fp2_2)
  let tau2 := Nat.ble 1 bp1_on_t1
  let tau1 := Nat.ble 1 bp2_on_t0
  let wm1 := if tau1 then runTree23 1 0 wp1_0 wp1_1 fp1_0 fp1_1 fp1_2
             else runTree23 0 1 wp1_0 wp1_1 fp1_0 fp1_1 fp1_2
  let wm2 := if tau2 then runTree23 1 0 wp2_0 wp2_1 fp2_0 fp2_1 fp2_2
             else runTree23 0 1 wp2_0 wp2_1 fp2_0 fp2_1 fp2_2
  let shift3 (x : Option Nat) : Option Nat := match x with | some k => some (k + 3) | none => none
  (⟨wm1.1, wm1.2, shift3 wm2.1, shift3 wm2.2⟩, (tau1, tau2))

def runUnidir46 (P : Profile46) : Matching4 :=
  let wp1_0 := restrictW P.wp0 0
  let wp1_1 := restrictW P.wp1 0
  let fp1_0 := restrictF P.fp0 0
  let fp1_1 := restrictF P.fp1 0
  let fp1_2 := restrictF P.fp2 0
  let wp2_0 := restrictW P.wp2 3
  let wp2_1 := restrictW P.wp3 3
  let fp2_0 := restrictF P.fp3 2
  let fp2_1 := restrictF P.fp4 2
  let fp2_2 := restrictF P.fp5 2
  let bp1_on_t1 := countBP23 wp1_0 wp1_1 fp1_0 fp1_1 fp1_2 (runTree23 1 0 wp1_0 wp1_1 fp1_0 fp1_1 fp1_2)
  let tau2 := Nat.ble 1 bp1_on_t1
  let wm1 := runTree23 0 1 wp1_0 wp1_1 fp1_0 fp1_1 fp1_2
  let wm2 := if tau2 then runTree23 1 0 wp2_0 wp2_1 fp2_0 fp2_1 fp2_2
             else runTree23 0 1 wp2_0 wp2_1 fp2_0 fp2_1 fp2_2
  let shift3 (x : Option Nat) : Option Nat := match x with | some k => some (k + 3) | none => none
  ⟨wm1.1, wm1.2, shift3 wm2.1, shift3 wm2.2⟩

def allPairs46 : List (Nat × Nat) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
   (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
   (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5),
   (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5)]

def countBP46 (P : Profile46) (M : Matching4) : Nat :=
  (allPairs46.filter (fun wf =>
    let (w, f) := wf
    let mw := getWMatch M w
    let mf := getFMatch M f
    (mw != some f) && prefersTo (getWPref P w) f mw && prefersTo (getFPref P f) w mf)).length

def sharpProfile46 : Profile46 :=
  { wp0 := [3, 4, 5], wp1 := [3, 4, 5], wp2 := [0, 1, 2, 4], wp3 := [0, 1, 2, 3],
    fp0 := [2, 3], fp1 := [2, 3], fp2 := [2, 3],
    fp3 := [0, 1, 3], fp4 := [0, 1, 2], fp5 := [0, 1] }

def unidir16Profile46 : Profile46 :=
  { wp0 := [3, 4, 5, 1], wp1 := [3, 4, 5, 0], wp2 := [0, 1, 2, 4], wp3 := [0, 1, 2, 3],
    fp0 := [2, 3, 1], fp1 := [2, 3, 0], fp2 := [2, 3],
    fp3 := [0, 1, 3], fp4 := [0, 1, 2], fp5 := [0, 1] }

def wgspTrue46 : Profile46 :=
  { wp0 := [1, 0], wp1 := [], wp2 := [4, 3], wp3 := [3, 4],
    fp0 := [0], fp1 := [0], fp2 := [], fp3 := [2, 3], fp4 := [3, 2], fp5 := [] }

def wgspW0Only46 : Profile46 := { wgspTrue46 with wp0 := [0, 1] }
def wgspW2Only46 : Profile46 := { wgspTrue46 with wp2 := [4] }
def wgspJoint46 : Profile46 := { wgspTrue46 with wp0 := [0, 1], wp2 := [4] }

theorem m4_n6_sharp_14bp_witness_rfl :
    countBP46 sharpProfile46 (runBowtie46 sharpProfile46).1 = 14 := rfl

theorem m4_n6_unidirectional_16bp_witness_rfl :
    countBP46 unidir16Profile46 (runUnidir46 unidir16Profile46) = 16 := rfl

theorem m4_n6_wgsp_coalition_strict_gain_rfl :
    runBowtie46 wgspTrue46 = (⟨some 0, none, some 3, some 4⟩, (false, false)) ∧
    runBowtie46 wgspJoint46 = (⟨some 1, none, some 4, some 3⟩, (true, true)) ∧
    prefersTo wgspTrue46.wp0 1 (some 0) = true ∧
    prefersTo wgspTrue46.wp2 4 (some 3) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem m4_n6_wgsp_unilateral_no_gain_rfl :
    (runBowtie46 wgspW0Only46).1 = ⟨some 0, none, some 4, some 3⟩ ∧
    (runBowtie46 wgspW2Only46).1 = ⟨some 1, none, none, some 4⟩ :=
  ⟨rfl, rfl⟩

end Konu12SpdSection5Bowtie
