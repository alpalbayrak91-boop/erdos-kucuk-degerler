/-!
# Node-Kayles on Trees: Verified Constructive `mex`, Complete Double-Star Classification,
# Nimber-2 Spectral Gap, and Infinite Asymmetric P-Position Separation Beyond MirrorInvariant

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: FLEX-202612150616-C9B1C1 (KONU-3-LEAN4-META-DENETIM)

## Scope
Proves unconditionally in Pure-Init Lean 4 (no Mathlib, no sorry, no native_decide, no decide):
1. Full specification of constructive Sprague-Grundy `mex` on `List Nat`:
   - `mex_not_memNat`: `memNat (mex S) S = false`
   - `lt_mex_memNat`: `∀ y < mex S, memNat y S = true`
   - `mex_eq_iff`: `mex S = g ↔ memNat g S = false ∧ ∀ y < g, memNat y S = true`
2. Complete universal Sprague-Grundy classification of non-degenerate Double-Star trees `S_{a1+1, b1+1}`:
   - `grundyBiStarPos_exact`: `0` when `a1, b1` even (`a, b` odd), `1` when `a1, b1` odd (`a, b` even), `3` otherwise.
   - `grundyBiStarPos_eq_zero_iff`: `S_{a,b}` (`a,b >= 1`) is a P-position iff both leaf counts `a, b` are odd.
   - `grundyBiStarPos_ne_two`: Universal nimber-2 spectral gap (`G(S_{a,b}) ≠ 2` for all `a, b >= 1`).
   - `grundyBiStarPos_period_two_left` and `grundyBiStarPos_period_two_right`: Universal period-2 leaf-pair invariance.
3. Infinite Asymmetric P-Position Separation Beyond `MirrorInvariant`:
   - `asymBiStar_grundy_zero`: For every `k : Nat`, `S_{1, 2k+1}` has Grundy value `0` (P-position).
   - `asymBiStar_no_mirror_invariant`: For every `k >= 1` (`S_{1,3}, S_{1,5}, ...` on `2k+4 >= 6` vertices),
     `asymBiStarAdj k` admits NO fixed-point-free non-adjacent automorphism involution (`MirrorInvariant`).
Does NOT formalize finite enumeration of `A000055(1..19)` inside Lean.
-/

namespace NodeKaylesBiStarAndAsymmetricP

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | h :: t => (h == x) || memNat x t

def filterNe (v : Nat) : List Nat → List Nat
  | [] => []
  | h :: t => if h == v then filterNe v t else h :: filterNe v t

theorem filterNe_length_le (v : Nat) : ∀ (L : List Nat), (filterNe v L).length ≤ L.length
  | [] => Nat.le_refl 0
  | h :: t => by
    simp only [filterNe]
    cases h == v with
    | true =>
      simp only [↓reduceIte, List.length_cons]
      have ih := filterNe_length_le v t
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have ih := filterNe_length_le v t
      omega

theorem filterNe_length_lt_of_memNat (v : Nat) :
    ∀ (L : List Nat), memNat v L = true → (filterNe v L).length < L.length
  | [], h => by simp [memNat] at h
  | a :: t, h => by
    simp only [memNat] at h
    simp only [filterNe]
    cases hav : (a == v) with
    | true =>
      simp only [↓reduceIte, List.length_cons]
      have hle := filterNe_length_le v t
      omega
    | false =>
      rw [hav, Bool.false_or] at h
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have ih := filterNe_length_lt_of_memNat v t h
      omega

theorem memNat_filterNe_of_ne (v x : Nat) (hne : x ≠ v) :
    ∀ (L : List Nat), memNat x (filterNe v L) = memNat x L
  | [] => rfl
  | a :: t => by
    simp only [filterNe]
    cases hav : (a == v) with
    | true =>
      have haeq : a = v := LawfulBEq.eq_of_beq hav
      subst haeq
      have hax : (a == x) = false := by
        cases hbx : (a == x) with
        | false => rfl
        | true =>
          exfalso
          exact hne (LawfulBEq.eq_of_beq hbx).symm
      simp only [↓reduceIte, memNat, hax, Bool.false_or]
      exact memNat_filterNe_of_ne a x hne t
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, memNat]
      rw [memNat_filterNe_of_ne v x hne t]

def mexAux (S : List Nat) (fuel : Nat) (cand : Nat) : Nat :=
  match fuel with
  | 0 => cand
  | fuel' + 1 =>
    if memNat cand S then mexAux S fuel' (cand + 1) else cand

def mex (S : List Nat) : Nat := mexAux S (S.length + 1) 0

theorem lt_mexAux_memNat (S : List Nat) :
    ∀ (fuel cand : Nat), (∀ y < cand, memNat y S = true) →
      ∀ y < mexAux S fuel cand, memNat y S = true
  | 0, cand, hprev, y, hy => hprev y hy
  | fuel' + 1, cand, hprev, y, hy => by
    simp only [mexAux] at hy
    cases hc : memNat cand S with
    | true =>
      rw [hc] at hy
      simp only [↓reduceIte] at hy
      apply lt_mexAux_memNat S fuel' (cand + 1) _ y hy
      intro z hz
      have hcases : z < cand ∨ z = cand := by omega
      rcases hcases with hlt | rfl
      · exact hprev z hlt
      · exact hc
    | false =>
      rw [hc] at hy
      simp only [Bool.false_eq_true, ↓reduceIte] at hy
      exact hprev y hy

theorem lt_mex_memNat (S : List Nat) (y : Nat) (hy : y < mex S) :
    memNat y S = true := by
  apply lt_mexAux_memNat S (S.length + 1) 0 _ y hy
  intro z hz
  omega

theorem mexAux_not_memNat (S : List Nat) :
    ∀ (fuel cand : Nat) (L : List Nat),
      L.length < fuel →
      (∀ x, cand ≤ x → memNat x S = true → memNat x L = true) →
      memNat (mexAux S fuel cand) S = false
  | 0, _, _, hlen, _ => by omega
  | fuel' + 1, cand, L, hlen, hcov => by
    simp only [mexAux]
    cases hc : memNat cand S with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hc
    | true =>
      simp only [↓reduceIte]
      have hmemL : memNat cand L = true := hcov cand (Nat.le_refl cand) hc
      have hlt : (filterNe cand L).length < L.length := filterNe_length_lt_of_memNat cand L hmemL
      apply mexAux_not_memNat S fuel' (cand + 1) (filterNe cand L)
      · omega
      · intro x hx hmemS
        have hne : x ≠ cand := by omega
        rw [memNat_filterNe_of_ne cand x hne L]
        exact hcov x (by omega) hmemS

theorem mex_not_memNat (S : List Nat) : memNat (mex S) S = false := by
  apply mexAux_not_memNat S (S.length + 1) 0 S (by omega)
  intro x _ hx
  exact hx

theorem mex_eq_iff (S : List Nat) (g : Nat) :
    mex S = g ↔ memNat g S = false ∧ ∀ y < g, memNat y S = true := by
  constructor
  · rintro rfl
    exact ⟨mex_not_memNat S, fun y hy => lt_mex_memNat S y hy⟩
  · rintro ⟨hgf, hlt⟩
    have hnot : memNat (mex S) S = false := mex_not_memNat S
    have htri : mex S < g ∨ g < mex S ∨ mex S = g := by omega
    rcases htri with h1 | h2 | h3
    · have htrue := hlt (mex S) h1
      rw [hnot] at htrue
      cases htrue
    · have htrue := lt_mex_memNat S g h2
      rw [hgf] at htrue
      cases htrue
    · exact h3

def grundyEdgeless : Nat → Nat
  | 0 => 0
  | m + 1 => mex [grundyEdgeless m]

theorem grundyEdgeless_eq_mod2 (m : Nat) : grundyEdgeless m = m % 2 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [grundyEdgeless, ih]
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · rw [h0]
      have h1' : (k + 1) % 2 = 1 := by omega
      rw [h1']
      rfl
    · rw [h1]
      have h0' : (k + 1) % 2 = 0 := by omega
      rw [h0']
      rfl

def grundyStar : Nat → Nat
  | 0 => mex [0]
  | k + 1 => mex [0, grundyEdgeless k]

theorem grundyStar_succ_exact (m : Nat) :
    grundyStar (m + 1) = if (m + 1) % 2 = 1 then 1 else 2 := by
  simp only [grundyStar, grundyEdgeless_eq_mod2]
  have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · rw [h0]
    have h1' : (m + 1) % 2 = 1 := by omega
    rw [h1']
    rfl
  · rw [h1]
    have h0' : (m + 1) % 2 = 0 := by omega
    rw [h0']
    rfl

def grundyBiStarPos (a1 b1 : Nat) : Nat :=
  mex [
    grundyEdgeless (b1 + 1),
    grundyEdgeless (a1 + 1),
    (grundyEdgeless a1) ^^^ (grundyStar (b1 + 1)),
    (grundyEdgeless b1) ^^^ (grundyStar (a1 + 1))
  ]

theorem grundyBiStarPos_exact (a1 b1 : Nat) :
    grundyBiStarPos a1 b1 =
      if a1 % 2 = 0 ∧ b1 % 2 = 0 then 0
      else if a1 % 2 = 1 ∧ b1 % 2 = 1 then 1
      else 3 := by
  simp only [grundyBiStarPos, grundyEdgeless_eq_mod2, grundyStar_succ_exact]
  have ha : a1 % 2 = 0 ∨ a1 % 2 = 1 := by omega
  have hb : b1 % 2 = 0 ∨ b1 % 2 = 1 := by omega
  rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
  · have ha1' : (a1 + 1) % 2 = 1 := by omega
    have hb1' : (b1 + 1) % 2 = 1 := by omega
    rw [ha0, hb0, ha1', hb1']
    rfl
  · have ha1' : (a1 + 1) % 2 = 1 := by omega
    have hb1' : (b1 + 1) % 2 = 0 := by omega
    rw [ha0, hb1, ha1', hb1']
    rfl
  · have ha1' : (a1 + 1) % 2 = 0 := by omega
    have hb1' : (b1 + 1) % 2 = 1 := by omega
    rw [ha1, hb0, ha1', hb1']
    rfl
  · have ha1' : (a1 + 1) % 2 = 0 := by omega
    have hb1' : (b1 + 1) % 2 = 0 := by omega
    rw [ha1, hb1, ha1', hb1']
    rfl

theorem grundyBiStarPos_eq_zero_iff (a1 b1 : Nat) :
    grundyBiStarPos a1 b1 = 0 ↔ a1 % 2 = 0 ∧ b1 % 2 = 0 := by
  rw [grundyBiStarPos_exact]
  have ha : a1 % 2 = 0 ∨ a1 % 2 = 1 := by omega
  have hb : b1 % 2 = 0 ∨ b1 % 2 = 1 := by omega
  rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1 <;> simp [*]

theorem grundyBiStarPos_ne_two (a1 b1 : Nat) :
    grundyBiStarPos a1 b1 ≠ 2 := by
  rw [grundyBiStarPos_exact]
  have ha : a1 % 2 = 0 ∨ a1 % 2 = 1 := by omega
  have hb : b1 % 2 = 0 ∨ b1 % 2 = 1 := by omega
  rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1 <;> simp [*]

theorem grundyBiStarPos_period_two_left (a1 b1 : Nat) :
    grundyBiStarPos (a1 + 2) b1 = grundyBiStarPos a1 b1 := by
  rw [grundyBiStarPos_exact (a1 + 2) b1, grundyBiStarPos_exact a1 b1]
  have h : (a1 + 2) % 2 = a1 % 2 := by omega
  rw [h]

theorem grundyBiStarPos_period_two_right (a1 b1 : Nat) :
    grundyBiStarPos a1 (b1 + 2) = grundyBiStarPos a1 b1 := by
  rw [grundyBiStarPos_exact a1 (b1 + 2), grundyBiStarPos_exact a1 b1]
  have h : (b1 + 2) % 2 = b1 % 2 := by omega
  rw [h]

theorem asymBiStar_grundy_zero (k : Nat) : grundyBiStarPos 0 (2 * k) = 0 := by
  rw [grundyBiStarPos_eq_zero_iff]
  omega

structure MirrorInvariant {V : Type} (adj : V → V → Prop) (sigma : V → V) (S : V → Prop) : Prop where
  invol : ∀ x, sigma (sigma x) = x
  no_fix : ∀ x, sigma x ≠ x
  aut : ∀ x y, adj (sigma x) (sigma y) ↔ adj x y
  non_adj : ∀ x, ¬ adj x (sigma x)
  closed : ∀ x, S x ↔ S (sigma x)

def asymBiStarAdj (k : Nat) (u v : Fin (2 * k + 4)) : Prop :=
  (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2)) ∨
  (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2)) ∨
  (u.val = 1 ∧ 3 ≤ v.val) ∨
  (v.val = 1 ∧ 3 ≤ u.val)

def HasThreeNeighbors {V : Type} (adj : V → V → Prop) (x : V) : Prop :=
  ∃ y1 y2 y3, y1 ≠ y2 ∧ y1 ≠ y3 ∧ y2 ≠ y3 ∧ adj x y1 ∧ adj x y2 ∧ adj x y3

theorem asymBiStar_hub2_hasThree (k : Nat) (hk : 1 ≤ k) :
    HasThreeNeighbors (asymBiStarAdj k) ⟨1, by omega⟩ := by
  refine ⟨⟨0, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; injection h with h'; omega
  · intro h; injection h with h'; omega
  · intro h; injection h with h'; omega
  · unfold asymBiStarAdj; right; left; exact ⟨rfl, Or.inl rfl⟩
  · unfold asymBiStarAdj; right; right; left; exact ⟨rfl, Nat.le_refl 3⟩
  · unfold asymBiStarAdj; right; right; left; exact ⟨rfl, Nat.le_succ 3⟩

theorem asymBiStar_hasThree_unique (k : Nat) (x : Fin (2 * k + 4))
    (h3 : HasThreeNeighbors (asymBiStarAdj k) x) : x = ⟨1, by omega⟩ := by
  rcases h3 with ⟨y1, y2, y3, h12, h13, h23, ha1, ha2, ha3⟩
  have hx_cases : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ 3 ≤ x.val := by omega
  rcases hx_cases with hx0 | hx1 | hx2 | hx3
  · have hy1 : y1.val = 1 ∨ y1.val = 2 := by unfold asymBiStarAdj at ha1; omega
    have hy2 : y2.val = 1 ∨ y2.val = 2 := by unfold asymBiStarAdj at ha2; omega
    have hy3 : y3.val = 1 ∨ y3.val = 2 := by unfold asymBiStarAdj at ha3; omega
    have heq : y1.val = y2.val ∨ y1.val = y3.val ∨ y2.val = y3.val := by omega
    rcases heq with e12 | e13 | e23
    · exfalso; exact h12 (Fin.ext e12)
    · exfalso; exact h13 (Fin.ext e13)
    · exfalso; exact h23 (Fin.ext e23)
  · exact Fin.ext hx1
  · have hy1 : y1.val = 0 := by unfold asymBiStarAdj at ha1; omega
    have hy2 : y2.val = 0 := by unfold asymBiStarAdj at ha2; omega
    exfalso; exact h12 (Fin.ext (by omega))
  · have hy1 : y1.val = 1 := by unfold asymBiStarAdj at ha1; omega
    have hy2 : y2.val = 1 := by unfold asymBiStarAdj at ha2; omega
    exfalso; exact h12 (Fin.ext (by omega))

theorem hasThree_map_of_mirror {V : Type} {adj : V → V → Prop} {sigma : V → V} {S : V → Prop}
    (hM : MirrorInvariant adj sigma S) {x : V} (hx : HasThreeNeighbors adj x) :
    HasThreeNeighbors adj (sigma x) := by
  rcases hx with ⟨y1, y2, y3, h12, h13, h23, ha1, ha2, ha3⟩
  refine ⟨sigma y1, sigma y2, sigma y3, ?_, ?_, ?_, (hM.aut x y1).mpr ha1, (hM.aut x y2).mpr ha2, (hM.aut x y3).mpr ha3⟩
  · intro heq; apply h12; have := congrArg sigma heq; rw [hM.invol, hM.invol] at this; exact this
  · intro heq; apply h13; have := congrArg sigma heq; rw [hM.invol, hM.invol] at this; exact this
  · intro heq; apply h23; have := congrArg sigma heq; rw [hM.invol, hM.invol] at this; exact this

theorem asymBiStar_no_mirror_invariant (k : Nat) (hk : 1 ≤ k) :
    ¬ ∃ sigma, MirrorInvariant (asymBiStarAdj k) sigma (fun _ => True) := by
  rintro ⟨sigma, hM⟩
  let c2 : Fin (2 * k + 4) := ⟨1, by omega⟩
  have h3 : HasThreeNeighbors (asymBiStarAdj k) c2 := asymBiStar_hub2_hasThree k hk
  have h3s : HasThreeNeighbors (asymBiStarAdj k) (sigma c2) := hasThree_map_of_mirror hM h3
  have hfix : sigma c2 = c2 := asymBiStar_hasThree_unique k (sigma c2) h3s
  exact hM.no_fix c2 hfix

end NodeKaylesBiStarAndAsymmetricP
