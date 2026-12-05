/-!
# Eq5093 (Kisielewicz) & Eq41179 Structural Invariants (Pure-Init Lean 4)

Reference: `teorth/equational_theories` Issue #1529 and PR #1534.
- `E5093`:  `x = y ◇ (y ◇ (y ◇ (x ◇ (z ◇ y))))`
- `E41179`: `x = ((((y ◇ z) ◇ x) ◇ y) ◇ y) ◇ y` (the left-right dual of `E5093`)

## What this file proves (zero `Mathlib`, zero `sorry`)
1. `E5093_iff_E41179_dual`: Exact left-right duality `E5093 mul ↔ E41179 (fun a b => mul b a)`.
2. `E5093_left_surjective`: In every `E5093` magma, every left multiplication `L_y := fun w => mul y w` is surjective (and dually `E41179_right_surjective`).
3. `E5093_left_cancel_implies_trivial`: Every left-cancellative `E5093` magma is subsingleton (`∀ a b : G, a = b`).
4. `E41179_right_cancel_implies_trivial`: Dual statement for right-cancellative `E41179` magmas.
5. `Fin_surj_implies_inj`: Pure-Init Lean 4 pigeonhole theorem on `Fin n` (every surjective `f : Fin n → Fin n` is injective).
6. `E5093_finite_trivial` & `E41179_finite_trivial`: No nontrivial finite magma on `Fin n` satisfies `E5093` or `E41179` (and `E5093_bijection_fin_trivial` for any type in bijection with `Fin n`).
7. `E5093_nontrivial_not_all_left_injective` & `E5093_nontrivial_exists_noninjective_left_mul`:
   Every nontrivial `E5093` magma must break left-multiplication injectivity for at least one `y : G`
   (explaining why the Issue #1529 infinite partial-table extension via `u -y-> v -y-> w -y-> x` chains
   must introduce collisions in some `L_y`).

## What this file does NOT prove
- It does NOT formalize the full infinite greedy / colimit partial-table construction of a nontrivial
  model of `E5093` (see PR #1534 in `teorth/equational_theories` for the full infinite magma construction).
- It does NOT prove Austin's full implication separation (`E5093 ⊬ E2` via an infinite model in Lean);
  rather, it proves the universal structural invariants and finite-model impossibility obstructions
  that constrain any nontrivial model of `E5093` and `E41179`.
-/

namespace Eq5093Austin

/-- Kisielewicz's Equation 5093: `x = y ◇ (y ◇ (y ◇ (x ◇ (z ◇ y))))`. -/
def E5093 {G : Type u} (mul : G → G → G) : Prop :=
  ∀ x y z : G, x = mul y (mul y (mul y (mul x (mul z y))))

/-- Dual Equation 41179: `x = ((((y ◇ z) ◇ x) ◇ y) ◇ y) ◇ y`. -/
def E41179 {G : Type u} (mul : G → G → G) : Prop :=
  ∀ x y z : G, x = mul (mul (mul (mul (mul y z) x) y) y) y

/-- Exact duality preservation between `E5093` and `E41179` under opposite multiplication. -/
theorem E5093_iff_E41179_dual {G : Type u} (mul : G → G → G) :
    E5093 mul ↔ E41179 (fun a b => mul b a) :=
  Iff.rfl

/-- In any `E5093` magma, every left multiplication `L_y` is surjective. -/
theorem E5093_left_surjective {G : Type u} (mul : G → G → G) (h : E5093 mul) :
    ∀ y x : G, ∃ w : G, mul y w = x := by
  intro y x
  exact ⟨mul y (mul y (mul x (mul x y))), (h x y x).symm⟩

/-- Dual: in any `E41179` magma, every right multiplication `R_y` is surjective. -/
theorem E41179_right_surjective {G : Type u} (mul : G → G → G) (h : E41179 mul) :
    ∀ y x : G, ∃ w : G, mul w y = x :=
  E5093_left_surjective (fun a b => mul b a) ((E5093_iff_E41179_dual (fun a b => mul b a)).mpr h)

/-- Every left-cancellative `E5093` magma is trivial (`∀ a b : G, a = b`). -/
theorem E5093_left_cancel_implies_trivial {G : Type u} (mul : G → G → G)
    (h : E5093 mul)
    (h_cancel : ∀ y a b : G, mul y a = mul y b → a = b) :
    ∀ a b : G, a = b := by
  have h_left_indep : ∀ z₁ z₂ y : G, mul z₁ y = mul z₂ y := by
    intro z₁ z₂ y
    have h1 : mul y (mul y (mul y (mul y (mul z₁ y)))) =
              mul y (mul y (mul y (mul y (mul z₂ y)))) :=
      (h y y z₁).symm.trans (h y y z₂)
    have h2 := h_cancel y _ _ h1
    have h3 := h_cancel y _ _ h2
    have h4 := h_cancel y _ _ h3
    exact h_cancel y _ _ h4
  intro a b
  have ha := h a a a
  have hb := h b a a
  have heq : mul a (mul a a) = mul b (mul a a) := h_left_indep a b (mul a a)
  rw [ha, hb, heq]

/-- Dual: every right-cancellative `E41179` magma is trivial (`∀ a b : G, a = b`). -/
theorem E41179_right_cancel_implies_trivial {G : Type u} (mul : G → G → G)
    (h : E41179 mul)
    (h_cancel : ∀ y a b : G, mul a y = mul b y → a = b) :
    ∀ a b : G, a = b := by
  have h5093 : E5093 (fun a b => mul b a) := h
  exact E5093_left_cancel_implies_trivial (fun a b => mul b a) h5093 h_cancel

/-! ## Pure-Init Pigeonhole Principle on `Fin n` -/

/-- Transposition on `Fin m` swapping `i` and `j`. -/
def finSwap {m : Nat} (i j x : Fin m) : Fin m :=
  if x = i then j else if x = j then i else x

theorem finSwap_involutive {m : Nat} (i j x : Fin m) :
    finSwap i j (finSwap i j x) = x := by
  unfold finSwap
  by_cases hxi : x = i
  · subst hxi
    simp only [↓reduceIte]
    by_cases hji : j = x
    · subst hji; simp
    · simp [hji]
  · by_cases hxj : x = j
    · subst hxj
      simp [hxi]
    · simp [hxi, hxj]

theorem finSwap_inj {m : Nat} (i j a b : Fin m)
    (h : finSwap i j a = finSwap i j b) : a = b := by
  have h2 := congrArg (finSwap i j) h
  rw [finSwap_involutive, finSwap_involutive] at h2
  exact h2

theorem finSwap_surj {m : Nat} (i j y : Fin m) :
    ∃ x : Fin m, finSwap i j x = y :=
  ⟨finSwap i j y, finSwap_involutive i j y⟩

theorem finSwap_right {m : Nat} (i j : Fin m) :
    finSwap i j j = i := by
  unfold finSwap
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

private theorem fin_lt_of_ne_last {n : Nat} (x : Fin (n + 1))
    (hx : x ≠ ⟨n, Nat.lt_succ_self n⟩) : x.val < n := by
  have hle : x.val ≤ n := Nat.le_of_lt_succ x.isLt
  match Nat.eq_or_lt_of_le hle with
  | Or.inl heq =>
    exfalso
    apply hx
    exact Fin.ext heq
  | Or.inr hlt => exact hlt

/-- Pure-Init Lean 4 pigeonhole theorem: every surjective endofunction on `Fin n` is injective. -/
theorem Fin_surj_implies_inj :
    ∀ {n : Nat} (f : Fin n → Fin n),
      (∀ y : Fin n, ∃ x : Fin n, f x = y) →
      (∀ a b : Fin n, f a = f b → a = b)
  | 0, _, _ => fun a _ _ => a.elim0
  | n + 1, f, hsurj => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    obtain ⟨k, hk⟩ := hsurj last
    let g : Fin (n + 1) → Fin (n + 1) := fun x => f (finSwap k last x)
    have hg_last : g last = last := by
      show f (finSwap k last last) = last
      rw [finSwap_right]
      exact hk
    have hg_surj : ∀ y : Fin (n + 1), ∃ x : Fin (n + 1), g x = y := by
      intro y
      obtain ⟨u, hu⟩ := hsurj y
      exact ⟨finSwap k last u, by show f (finSwap k last (finSwap k last u)) = y; rw [finSwap_involutive]; exact hu⟩
    have hg_inj : ∀ a b : Fin (n + 1), g a = g b → a = b := by
      cases n with
      | zero =>
        intro a b _
        apply Fin.ext
        have ha : a.val = 0 := Nat.lt_one_iff.mp a.isLt
        have hb : b.val = 0 := Nat.lt_one_iff.mp b.isLt
        exact ha.trans hb.symm
      | succ m =>
        let g' : Fin (m + 1) → Fin (m + 1) := fun x =>
          let r := g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
          if hlt : r.val < m + 1 then ⟨r.val, hlt⟩ else ⟨0, Nat.zero_lt_succ m⟩
        have hg'_surj : ∀ y : Fin (m + 1), ∃ x : Fin (m + 1), g' x = y := by
          intro y
          let y' : Fin (m + 2) := ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩
          obtain ⟨u, hu⟩ := hg_surj y'
          have hu_ne : u ≠ last := by
            intro h_eq
            rw [h_eq, hg_last] at hu
            have hval : m + 1 = y.val := congrArg Fin.val hu
            exact Nat.ne_of_gt y.isLt hval
          have hu_lt : u.val < m + 1 := fin_lt_of_ne_last u hu_ne
          refine ⟨⟨u.val, hu_lt⟩, ?_⟩
          have hgu : g ⟨u.val, Nat.lt_succ_of_lt hu_lt⟩ = y' := hu
          show (if hlt : (g ⟨u.val, Nat.lt_succ_of_lt hu_lt⟩).val < m + 1
                then ⟨(g ⟨u.val, Nat.lt_succ_of_lt hu_lt⟩).val, hlt⟩
                else ⟨0, Nat.zero_lt_succ m⟩) = y
          rw [hgu]
          simp [y', y.isLt]
        have hg'_inj : ∀ a b : Fin (m + 1), g' a = g' b → a = b :=
          Fin_surj_implies_inj g' hg'_surj
        have h_no_last : ∀ x : Fin (m + 1), g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ last := by
          intro x hgx
          let z0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
          let z0' : Fin (m + 2) := ⟨0, Nat.zero_lt_succ (m + 1)⟩
          obtain ⟨u, hu⟩ := hg_surj z0'
          have hu_ne : u ≠ last := by
            intro h_eq
            rw [h_eq, hg_last] at hu
            have hval : m + 1 = 0 := congrArg Fin.val hu
            exact Nat.succ_ne_zero m hval
          have hu_lt : u.val < m + 1 := fin_lt_of_ne_last u hu_ne
          let u' : Fin (m + 1) := ⟨u.val, hu_lt⟩
          have hgu' : g' u' = z0 := by
            have hgu : g ⟨u'.val, Nat.lt_succ_of_lt u'.isLt⟩ = z0' := hu
            show (if hlt : (g ⟨u'.val, Nat.lt_succ_of_lt u'.isLt⟩).val < m + 1
                  then ⟨(g ⟨u'.val, Nat.lt_succ_of_lt u'.isLt⟩).val, hlt⟩
                  else z0) = z0
            rw [hgu]
            simp [z0', z0]
          have hgx' : g' x = z0 := by
            show (if hlt : (g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < m + 1
                  then ⟨(g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, hlt⟩
                  else z0) = z0
            rw [hgx]
            have hnot : ¬ (m + 1 < m + 1) := Nat.lt_irrefl (m + 1)
            simp [last, hnot]
          have hxu : x = u' := hg'_inj x u' (hgx'.trans hgu'.symm)
          rw [hxu] at hgx
          have hcontra : last = z0' := hgx.symm.trans hu
          have hval : m + 1 = 0 := congrArg Fin.val hcontra
          exact Nat.succ_ne_zero m hval
        intro a b hab
        by_cases ha : a = last
        · by_cases hb : b = last
          · exact ha.trans hb.symm
          · exfalso
            have hb_lt : b.val < m + 1 := fin_lt_of_ne_last b hb
            have hgb : g ⟨b.val, Nat.lt_succ_of_lt hb_lt⟩ = last := by
              have hb_eq : (⟨b.val, Nat.lt_succ_of_lt hb_lt⟩ : Fin (m + 2)) = b := rfl
              rw [hb_eq, ← hab, ha, hg_last]
            exact h_no_last ⟨b.val, hb_lt⟩ hgb
        · by_cases hb : b = last
          · exfalso
            have ha_lt : a.val < m + 1 := fin_lt_of_ne_last a ha
            have hga : g ⟨a.val, Nat.lt_succ_of_lt ha_lt⟩ = last := by
              have ha_eq : (⟨a.val, Nat.lt_succ_of_lt ha_lt⟩ : Fin (m + 2)) = a := rfl
              rw [ha_eq, hab, hb, hg_last]
            exact h_no_last ⟨a.val, ha_lt⟩ hga
          · have ha_lt : a.val < m + 1 := fin_lt_of_ne_last a ha
            have hb_lt : b.val < m + 1 := fin_lt_of_ne_last b hb
            let a' : Fin (m + 1) := ⟨a.val, ha_lt⟩
            let b' : Fin (m + 1) := ⟨b.val, hb_lt⟩
            have hga_lt : (g a).val < m + 1 := fin_lt_of_ne_last (g a) (h_no_last a')
            have hgb_lt : (g b).val < m + 1 := fin_lt_of_ne_last (g b) (h_no_last b')
            have hga' : g' a' = ⟨(g a).val, hga_lt⟩ := by
              dsimp only [g', a']
              simp [hga_lt]
            have hgb' : g' b' = ⟨(g b).val, hgb_lt⟩ := by
              dsimp only [g', b']
              simp [hgb_lt]
            have hgab' : g' a' = g' b' := by
              rw [hga', hgb']
              exact Fin.ext (congrArg (fun x : Fin (m + 2) => x.val) hab)
            have hab' : a' = b' := hg'_inj a' b' hgab'
            exact Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) hab')
    intro a b hab
    have hgab : g (finSwap k last a) = g (finSwap k last b) := by
      show f (finSwap k last (finSwap k last a)) = f (finSwap k last (finSwap k last b))
      rw [finSwap_involutive, finSwap_involutive]
      exact hab
    exact finSwap_inj k last a b (hg_inj _ _ hgab)

/-! ## Finite-Model Impossibility for `E5093` and `E41179` -/

/-- Every finite `E5093` magma on `Fin n` is trivial (`∀ a b : Fin n, a = b`). -/
theorem E5093_finite_trivial (n : Nat) (op : Fin n → Fin n → Fin n)
    (h : E5093 op) : ∀ a b : Fin n, a = b := by
  apply E5093_left_cancel_implies_trivial op h
  intro y
  exact Fin_surj_implies_inj (fun w => op y w) (E5093_left_surjective op h y)

/-- Every finite `E41179` magma on `Fin n` is trivial (`∀ a b : Fin n, a = b`). -/
theorem E41179_finite_trivial (n : Nat) (op : Fin n → Fin n → Fin n)
    (h : E41179 op) : ∀ a b : Fin n, a = b :=
  E5093_finite_trivial n (fun a b => op b a) h

/-- Generalization: any `E5093` magma in bijection with `Fin n` is trivial. -/
theorem E5093_bijection_fin_trivial {G : Type u} (mul : G → G → G) (h : E5093 mul)
    (n : Nat) (toFin : G → Fin n) (ofFin : Fin n → G)
    (h_left : ∀ x : G, ofFin (toFin x) = x)
    (h_right : ∀ i : Fin n, toFin (ofFin i) = i) :
    ∀ a b : G, a = b := by
  let op : Fin n → Fin n → Fin n := fun i j => toFin (mul (ofFin i) (ofFin j))
  have hop : E5093 op := by
    intro x y z
    have hx := h (ofFin x) (ofFin y) (ofFin z)
    have h1 := congrArg toFin hx
    rw [h_right] at h1
    simpa only [op, h_left] using h1
  intro a b
  have hfin : toFin a = toFin b := E5093_finite_trivial n op hop (toFin a) (toFin b)
  calc
    a = ofFin (toFin a) := (h_left a).symm
    _ = ofFin (toFin b) := congrArg ofFin hfin
    _ = b := h_left b

/-! ## Necessity of Breaking Left-Injectivity in Infinite Partial-Table Models (Issue #1529) -/

/-- Structural 3-step chain of Issue #1529: for any `x, y, z`, setting `u = x ◇ (z ◇ y)`,
    `v = y ◇ u`, `w = y ◇ v` yields `y ◇ w = x`. -/
theorem E5093_chain_witness {G : Type u} (mul : G → G → G) (h : E5093 mul)
    (x y z : G) :
    ∃ u v w : G, u = mul x (mul z y) ∧ mul y u = v ∧ mul y v = w ∧ mul y w = x :=
  ⟨mul x (mul z y), mul y (mul x (mul z y)), mul y (mul y (mul x (mul z y))),
    rfl, rfl, rfl, (h x y z).symm⟩

/-- Constructive form: in any nontrivial `E5093` magma, it is impossible for every left
    multiplication `L_y` to be injective. -/
theorem E5093_nontrivial_not_all_left_injective {G : Type u} (mul : G → G → G)
    (h : E5093 mul) (h_nontriv : ∃ a b : G, a ≠ b) :
    ¬ (∀ y a b : G, mul y a = mul y b → a = b) := by
  intro h_cancel
  obtain ⟨a, b, hab⟩ := h_nontriv
  exact hab (E5093_left_cancel_implies_trivial mul h h_cancel a b)

/-- Classical existential form: in every nontrivial `E5093` magma, there exists at least one
    `y : G` whose left multiplication `L_y` is NOT injective (i.e., `∃ a ≠ b, y ◇ a = y ◇ b`). -/
theorem E5093_nontrivial_exists_noninjective_left_mul {G : Type u} (mul : G → G → G)
    (h : E5093 mul) (h_nontriv : ∃ a b : G, a ≠ b) :
    ∃ y a b : G, a ≠ b ∧ mul y a = mul y b := by
  apply Classical.byContradiction
  intro h_no
  apply E5093_nontrivial_not_all_left_injective mul h h_nontriv
  intro y a b heq
  apply Classical.byContradiction
  intro hne
  exact h_no ⟨y, a, b, hne, heq⟩

end Eq5093Austin

#print axioms Eq5093Austin.E5093_iff_E41179_dual
#print axioms Eq5093Austin.E5093_left_surjective
#print axioms Eq5093Austin.E5093_left_cancel_implies_trivial
#print axioms Eq5093Austin.E41179_right_cancel_implies_trivial
#print axioms Eq5093Austin.Fin_surj_implies_inj
#print axioms Eq5093Austin.E5093_finite_trivial
#print axioms Eq5093Austin.E41179_finite_trivial
#print axioms Eq5093Austin.E5093_bijection_fin_trivial
#print axioms Eq5093Austin.E5093_chain_witness
#print axioms Eq5093Austin.E5093_nontrivial_not_all_left_injective
#print axioms Eq5093Austin.E5093_nontrivial_exists_noninjective_left_mul
