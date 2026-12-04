import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Formal proof of `Erdos1189.erdos_1189.variants.simpson`

- What this file proves: Simpson's bound (Acta Arith. 45, 1985; BBMST24 Theorem 2.4):
  for every irreducible covering set `M : Finset ℕ` and every `n ∈ M`, `n ≤ 2 ^ (M.card - 1)`.
  Reproduces `Erdos1189.IsCoveringSet`, `Erdos1189.IsIrreducibleCoveringSet`, and the exact
  signature of `Erdos1189.erdos_1189.variants.simpson` from
  `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1189.lean`).
- What this file does NOT prove: the open parts `erdos_1189.parts.i`, `parts.ii`, `parts.iii`,
  Sun's theorem (`variants.sun` / `parts.iv`, already in open PR #8978), or BBMST's asymptotic
  bound (`variants.bbmst`).
-/

namespace Erdos1189

/-- `M` is a covering set: all its elements are `> 1` and some choice of residues
`a m (mod m)`, one for each `m ∈ M`, is such that every integer satisfies at least one of the
congruences. -/
def IsCoveringSet (M : Finset ℕ) : Prop :=
  (∀ m ∈ M, 1 < m) ∧ ∃ a : ℕ → ℤ, ∀ z : ℤ, ∃ m ∈ M, z ≡ a m [ZMOD m]

/-- `M` is an irreducible covering set: it is a covering set and no proper subset of it is. -/
def IsIrreducibleCoveringSet (M : Finset ℕ) : Prop :=
  IsCoveringSet M ∧ ∀ N : Finset ℕ, N ⊂ M → ¬ IsCoveringSet N

section SimpsonProof

private def Uncovered (cs : List (ℤ × ℕ)) (z : ℤ) : Prop :=
  ∀ c ∈ cs, ¬ (z ≡ c.1 [ZMOD c.2])

private instance instDecidableUncovered (cs : List (ℤ × ℕ)) (z : ℤ) :
    Decidable (Uncovered cs z) := by
  unfold Uncovered
  infer_instance

private def uncoveredCount (cs : List (ℤ × ℕ)) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun z : ℕ => Uncovered cs z)).card

private def reduceList (cs : List (ℤ × ℕ)) (p j : ℕ) : List (ℤ × ℕ) :=
  cs.filterMap fun c =>
    if p ∣ c.2 then
      if c.1 ≡ (j : ℤ) [ZMOD p] then
        some ((c.1 - j) / p, c.2 / p)
      else
        none
    else
      some ((c.1 - j) * Nat.gcdA p c.2, c.2)

private lemma modEq_shift_of_coprime {p m : ℕ} (hcop : Nat.Coprime p m) (j a y : ℤ) :
    j + (p : ℤ) * y ≡ a [ZMOD m] ↔ y ≡ (a - j) * Nat.gcdA p m [ZMOD m] := by
  have hbez : (p : ℤ) * Nat.gcdA p m ≡ 1 [ZMOD m] := by
    have h1 : (Nat.gcd p m : ℤ) = (p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m :=
      Nat.gcd_eq_gcd_ab p m
    rw [hcop.gcd_eq_one, Nat.cast_one] at h1
    rw [Int.modEq_iff_dvd]
    exact ⟨Nat.gcdB p m, by omega⟩
  constructor
  · intro h
    have h2 : (p : ℤ) * y ≡ a - j [ZMOD m] := by
      have := h.sub_right j
      simpa [add_sub_cancel_left] using this
    have h3 : (p : ℤ) * Nat.gcdA p m * y ≡ (a - j) * Nat.gcdA p m [ZMOD m] := by
      have := h2.mul_right (Nat.gcdA p m)
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have h4 : (p : ℤ) * Nat.gcdA p m * y ≡ 1 * y [ZMOD m] := hbez.mul_right y
    simpa using h4.symm.trans h3
  · intro h
    have h2 : (p : ℤ) * y ≡ (a - j) * ((p : ℤ) * Nat.gcdA p m) [ZMOD m] := by
      have := h.mul_left (p : ℤ)
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have h3 : (a - j) * ((p : ℤ) * Nat.gcdA p m) ≡ (a - j) * 1 [ZMOD m] :=
      hbez.mul_left (a - j)
    have h4 : (p : ℤ) * y ≡ a - j [ZMOD m] := by
      simpa using h2.trans h3
    have h5 := h4.add_left j
    simpa [add_sub_cancel] using h5

private lemma modEq_shift_of_dvd {p m : ℕ} (hp : 0 < p) (hdvd : p ∣ m) {j a : ℤ}
    (haj : a ≡ j [ZMOD p]) (y : ℤ) :
    j + (p : ℤ) * y ≡ a [ZMOD m] ↔ y ≡ (a - j) / p [ZMOD (m / p)] := by
  have hm : (m : ℤ) = (p : ℤ) * ((m / p : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hdvd_aj : (p : ℤ) ∣ (a - j) := Int.modEq_iff_dvd.mp haj.symm
  have haj_eq : (p : ℤ) * ((a - j) / p) = a - j := Int.mul_ediv_cancel' hdvd_aj
  have hpz : (p : ℤ) ≠ 0 := by omega
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have hsub : a - (j + (p : ℤ) * y) = (p : ℤ) * ((a - j) / p - y) := by
    rw [Int.mul_sub, haj_eq]; omega
  rw [hsub]
  conv_lhs => rw [hm]
  exact mul_dvd_mul_iff_left hpz

private lemma uncovered_reduceList_iff {cs : List (ℤ × ℕ)} {p : ℕ} (hp : p.Prime)
    (j : ℕ) (y : ℤ) :
    Uncovered (reduceList cs p j) y ↔ Uncovered cs ((j : ℤ) + (p : ℤ) * y) := by
  constructor
  · intro h c hc hmod
    by_cases hdvd : p ∣ c.2
    · have hmodp : (j : ℤ) + (p : ℤ) * y ≡ c.1 [ZMOD p] :=
        hmod.of_dvd (Int.ofNat_dvd.mpr hdvd)
      have hjp : (j : ℤ) + (p : ℤ) * y ≡ (j : ℤ) [ZMOD p] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-y, by rw [Int.mul_neg]; omega⟩
      have hcj : c.1 ≡ (j : ℤ) [ZMOD p] := hmodp.symm.trans hjp
      have hmem : ((c.1 - j) / p, c.2 / p) ∈ reduceList cs p j := by
        unfold reduceList
        rw [List.mem_filterMap]
        exact ⟨c, hc, by simp [hdvd, hcj]⟩
      have hy : y ≡ (c.1 - j) / p [ZMOD (c.2 / p)] :=
        (modEq_shift_of_dvd hp.pos hdvd hcj y).mp hmod
      exact h _ hmem hy
    · have hcop : Nat.Coprime p c.2 := hp.coprime_iff_not_dvd.mpr hdvd
      have hmem : ((c.1 - j) * Nat.gcdA p c.2, c.2) ∈ reduceList cs p j := by
        unfold reduceList
        rw [List.mem_filterMap]
        exact ⟨c, hc, by simp [hdvd]⟩
      have hy : y ≡ (c.1 - j) * Nat.gcdA p c.2 [ZMOD c.2] :=
        (modEq_shift_of_coprime hcop j c.1 y).mp hmod
      exact h _ hmem hy
  · intro h c' hc' hmod
    unfold reduceList at hc'
    rw [List.mem_filterMap] at hc'
    rcases hc' with ⟨c, hc, hopt⟩
    by_cases hdvd : p ∣ c.2
    · simp only [hdvd, ↓reduceIte] at hopt
      split_ifs at hopt with hcj
      simp only [Option.some.injEq] at hopt
      subst hopt
      have hz : (j : ℤ) + (p : ℤ) * y ≡ c.1 [ZMOD c.2] :=
        (modEq_shift_of_dvd hp.pos hdvd hcj y).mpr hmod
      exact h c hc hz
    · simp only [hdvd, ↓reduceIte, Option.some.injEq] at hopt
      subst hopt
      have hcop : Nat.Coprime p c.2 := hp.coprime_iff_not_dvd.mpr hdvd
      have hz : (j : ℤ) + (p : ℤ) * y ≡ c.1 [ZMOD c.2] :=
        (modEq_shift_of_coprime hcop j c.1 y).mpr hmod
      exact h c hc hz

private lemma reduceList_pos_dvd {cs : List (ℤ × ℕ)} {p L' : ℕ} (hp : p.Prime)
    (hcs : ∀ c ∈ cs, 0 < c.2 ∧ c.2 ∣ p * L') (j : ℕ) :
    ∀ c' ∈ reduceList cs p j, 0 < c'.2 ∧ c'.2 ∣ L' := by
  intro c' hc'
  unfold reduceList at hc'
  rw [List.mem_filterMap] at hc'
  rcases hc' with ⟨c, hc, hopt⟩
  rcases hcs c hc with ⟨hpos, hdvdL⟩
  by_cases hdvd : p ∣ c.2
  · simp only [hdvd, ↓reduceIte] at hopt
    split_ifs at hopt with hcj
    simp only [Option.some.injEq] at hopt
    subst hopt
    constructor
    · exact Nat.div_pos (Nat.le_of_dvd hpos hdvd) hp.pos
    · rcases hdvd with ⟨k, hk⟩
      rw [hk, Nat.mul_div_cancel_left _ hp.pos]
      rw [hk] at hdvdL
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvdL
  · simp only [hdvd, ↓reduceIte, Option.some.injEq] at hopt
    subst hopt
    refine ⟨hpos, ?_⟩
    exact (hp.coprime_iff_not_dvd.mpr hdvd).symm.dvd_of_dvd_mul_left hdvdL

private lemma reduceList_length_eq (cs : List (ℤ × ℕ)) (p j : ℕ) :
    (reduceList cs p j).length =
      (cs.filter (fun c => ¬ (p ∣ c.2))).length +
      (cs.filter (fun c => p ∣ c.2 ∧ c.1 ≡ (j : ℤ) [ZMOD p])).length := by
  induction cs with
  | nil => simp [reduceList]
  | cons c tl ih =>
    by_cases hdvd : p ∣ c.2
    · by_cases hcj : c.1 ≡ (j : ℤ) [ZMOD p]
      · simp [reduceList, hdvd, hcj] at ih ⊢
        omega
      · simp [reduceList, hdvd, hcj] at ih ⊢
        exact ih
    · simp [reduceList, hdvd] at ih ⊢
      omega

private lemma list_length_filter_split (cs : List (ℤ × ℕ)) (p : ℕ) :
    cs.length = (cs.filter (fun c => ¬ (p ∣ c.2))).length +
      (cs.filter (fun c => p ∣ c.2)).length := by
  induction cs with
  | nil => simp
  | cons c tl ih =>
    by_cases hdvd : p ∣ c.2
    · simp [hdvd] at ih ⊢; omega
    · simp [hdvd] at ih ⊢; omega

private lemma sum_filter_mod_eq (cs : List (ℤ × ℕ)) {p : ℕ} (hp : 0 < p) :
    (∑ j ∈ Finset.range p, (cs.filter (fun c => p ∣ c.2 ∧ c.1 ≡ (j : ℤ) [ZMOD p])).length) =
      (cs.filter (fun c => p ∣ c.2)).length := by
  induction cs with
  | nil => simp
  | cons c tl ih =>
    by_cases hdvd : p ∣ c.2
    · have hstep : ∀ j ∈ Finset.range p,
          ((c :: tl).filter (fun x => p ∣ x.2 ∧ x.1 ≡ (j : ℤ) [ZMOD p])).length =
          (if c.1 ≡ (j : ℤ) [ZMOD p] then 1 else 0) +
          (tl.filter (fun x => p ∣ x.2 ∧ x.1 ≡ (j : ℤ) [ZMOD p])).length := by
        intro j _
        by_cases hcj : c.1 ≡ (j : ℤ) [ZMOD p]
        · simp [hdvd, hcj, add_comm]
        · simp [hdvd, hcj]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih]
      have huniq : (∑ j ∈ Finset.range p, if c.1 ≡ (j : ℤ) [ZMOD p] then 1 else 0) = 1 := by
        let j0 : ℕ := (c.1 % (p : ℤ)).toNat
        have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
        have hj0_lt : j0 < p := by
          have h1 : 0 ≤ c.1 % (p : ℤ) := Int.emod_nonneg c.1 (ne_of_gt hpz)
          have h2 : c.1 % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos c.1 hpz
          omega
        have hj0_cast : (j0 : ℤ) = c.1 % (p : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg c.1 (ne_of_gt hpz))
        rw [Finset.sum_eq_single j0]
        · have hmod : c.1 ≡ (j0 : ℤ) [ZMOD p] := by
            rw [hj0_cast]
            exact (Int.mod_modEq c.1 p).symm
          simp [hmod]
        · intro j hj hne
          have hnot : ¬ (c.1 ≡ (j : ℤ) [ZMOD p]) := by
            intro hmod
            have h1 : (j : ℤ) % (p : ℤ) = c.1 % (p : ℤ) := hmod.symm
            have h2 : (j : ℤ) % (p : ℤ) = (j : ℤ) :=
              Int.emod_eq_of_lt (by omega) (by exact_mod_cast Finset.mem_range.mp hj)
            rw [h2, ← hj0_cast] at h1
            exact hne (by exact_mod_cast h1)
          simp [hnot]
        · intro hnot
          exact False.elim (hnot (Finset.mem_range.mpr hj0_lt))
      simp [hdvd, huniq, add_comm]
    · have hstep : ∀ j ∈ Finset.range p,
          ((c :: tl).filter (fun x => p ∣ x.2 ∧ x.1 ≡ (j : ℤ) [ZMOD p])).length =
          (tl.filter (fun x => p ∣ x.2 ∧ x.1 ≡ (j : ℤ) [ZMOD p])).length := by
        intro j _
        simp [hdvd]
      rw [Finset.sum_congr rfl hstep, ih]
      simp [hdvd]

private lemma uncoveredCount_mul (cs : List (ℤ × ℕ)) {p L' : ℕ} (hp : p.Prime) :
    uncoveredCount cs (p * L') =
      ∑ j ∈ Finset.range p, uncoveredCount (reduceList cs p j) L' := by
  unfold uncoveredCount
  have hcard :
      ((Finset.range (p * L')).filter (fun z : ℕ => Uncovered cs z)).card =
      (((Finset.range p) ×ˢ (Finset.range L')).filter
        (fun jy : ℕ × ℕ => Uncovered (reduceList cs p jy.1) jy.2)).card := by
    refine Finset.card_bij (fun z _ => (z % p, z / p)) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hz ⊢
      refine ⟨⟨Nat.mod_lt z hp.pos, (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [mul_comm] using hz.1)⟩, ?_⟩
      rw [uncovered_reduceList_iff hp]
      have hdiv : ((z % p : ℕ) : ℤ) + (p : ℤ) * ((z / p : ℕ) : ℤ) = (z : ℤ) := by
        exact_mod_cast (by have := Nat.mod_add_div z p; omega : z % p + p * (z / p) = z)
      rw [hdiv]
      exact hz.2
    · intro z₁ _ z₂ _ heq
      simp only [Prod.mk.injEq] at heq
      rw [← Nat.mod_add_div z₁ p, ← Nat.mod_add_div z₂ p, heq.1, heq.2]
    · intro jy hjy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjy
      refine ⟨jy.1 + p * jy.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · calc jy.1 + p * jy.2
              < p + p * jy.2 := Nat.add_lt_add_right hjy.1.1 _
            _ = p * (jy.2 + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
            _ ≤ p * L' := Nat.mul_le_mul_left p hjy.1.2
        · have := (uncovered_reduceList_iff hp jy.1 jy.2).mp hjy.2
          simpa using this
      · ext
        · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjy.1.1]
        · simp [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hjy.1.1]
  rw [hcard]
  have hbi :
      ((Finset.range p ×ˢ Finset.range L').filter
        (fun jy : ℕ × ℕ => Uncovered (reduceList cs p jy.1) jy.2)) =
      (Finset.range p).biUnion (fun j =>
        ((Finset.range L').filter (fun y : ℕ => Uncovered (reduceList cs p j) y)).image
          (fun y => (j, y))) := by
    ext ⟨j, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨hj, hy⟩, hunc⟩
      exact ⟨j, hj, y, ⟨hy, hunc⟩, rfl⟩
    · rintro ⟨j', hj', y', ⟨hy', hunc⟩, heq⟩
      cases heq
      exact ⟨⟨hj', hy'⟩, hunc⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩
    rcases hx₂ with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

private lemma list_lcm_coprime {cs : List (ℤ × ℕ)} {p : ℕ} (hp : p.Prime)
    (hnot : ∀ c ∈ cs, ¬ (p ∣ c.2)) :
    Nat.Coprime p (cs.foldr (fun c acc => Nat.lcm c.2 acc) 1) := by
  induction cs with
  | nil => simp
  | cons c tl ih =>
    simp only [List.foldr_cons]
    have h1 : Nat.Coprime p c.2 := hp.coprime_iff_not_dvd.mpr (hnot c (by simp))
    have h2 : Nat.Coprime p (tl.foldr (fun x acc => Nat.lcm x.2 acc) 1) :=
      ih (fun x hx => hnot x (by simp [hx]))
    exact (h1.mul_right h2).coprime_dvd_right
      (Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))

private lemma dvd_list_lcm {cs : List (ℤ × ℕ)} {c : ℤ × ℕ} (hc : c ∈ cs) :
    c.2 ∣ cs.foldr (fun x acc => Nat.lcm x.2 acc) 1 := by
  induction cs with
  | nil => simp at hc
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hc with rfl | htl
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih htl) (Nat.dvd_lcm_right _ _)

private lemma dvd_foldr_lcm {ms : List ℕ} {m : ℕ} (hm : m ∈ ms) :
    m ∣ ms.foldr Nat.lcm 1 := by
  induction ms with
  | nil => simp at hm
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih htl) (Nat.dvd_lcm_right _ _)

private lemma foldr_lcm_pos {ms : List ℕ} (hms : ∀ m ∈ ms, 0 < m) :
    0 < ms.foldr Nat.lcm 1 := by
  induction ms with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    have h1 : 0 < hd := hms hd (by simp)
    have h2 : 0 < tl.foldr Nat.lcm 1 := ih (fun x hx => hms x (by simp [hx]))
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

private lemma simpson_count_lemma :
    ∀ L : ℕ, 0 < L → ∀ cs : List (ℤ × ℕ),
      (∀ c ∈ cs, 0 < c.2 ∧ c.2 ∣ L) →
      (∃ z : ℤ, Uncovered cs z) →
      L ≤ 2 ^ cs.length * uncoveredCount cs L := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro hLpos cs hcs ⟨z₀, hz₀⟩
    by_cases hL1 : L = 1
    · subst hL1
      have hnil : cs = [] := by
        cases cs with
        | nil => rfl
        | cons c tl =>
          have h1 : c.2 = 1 := Nat.dvd_one.mp (hcs c (by simp)).2
          have hmod : z₀ ≡ c.1 [ZMOD c.2] := by
            rw [h1]
            exact Int.modEq_one
          exact False.elim (hz₀ c (by simp) hmod)
      subst hnil
      simp [uncoveredCount, Uncovered]
    · have hp : L.minFac.Prime := Nat.minFac_prime hL1
      set p := L.minFac
      have hpdvd : p ∣ L := Nat.minFac_dvd L
      set L' := L / p
      have hL_eq : L = p * L' := (Nat.mul_div_cancel' hpdvd).symm
      have hL'pos : 0 < L' := Nat.div_pos (Nat.le_of_dvd hLpos hpdvd) hp.pos
      have hL'lt : L' < L := Nat.div_lt_self hLpos hp.one_lt
      have hcs' : ∀ c ∈ cs, 0 < c.2 ∧ c.2 ∣ p * L' := by
        simpa [← hL_eq] using hcs
      rw [hL_eq, uncoveredCount_mul cs hp]
      set cs0 := cs.filter (fun c => ¬ (p ∣ c.2))
      set r0 := cs0.length
      set rj : ℕ → ℕ := fun j => (cs.filter (fun c => p ∣ c.2 ∧ c.1 ≡ (j : ℤ) [ZMOD p])).length
      have hlen_split : cs.length = r0 + ∑ j ∈ Finset.range p, rj j := by
        have h1 := list_length_filter_split cs p
        have h2 := sum_filter_mod_eq cs hp.pos
        dsimp only [r0, cs0, rj]
        omega
      set T := (Finset.range p).filter (fun j => 0 < rj j)
      by_cases hT : T.card < p
      · have hnotT_card : ((Finset.range p).filter (fun j => rj j = 0)).card = p - T.card := by
          have hdisj : Disjoint T ((Finset.range p).filter (fun j => rj j = 0)) := by
            rw [Finset.disjoint_filter]
            intro j _ h1 h2; omega
          have hunion : T ∪ ((Finset.range p).filter (fun j => rj j = 0)) = Finset.range p := by
            ext j
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, T]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h; by_cases h0 : rj j = 0 <;> [right; left] <;> exact ⟨h, by omega⟩
          have hsum := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_range] at hsum
          omega
        have hbound_zero : ∀ j ∈ (Finset.range p).filter (fun j => rj j = 0),
            L' ≤ 2 ^ r0 * uncoveredCount (reduceList cs p j) L' := by
          intro j hj
          have hj0 : rj j = 0 := (Finset.mem_filter.mp hj).2
          have hred_len : (reduceList cs p j).length = r0 := by
            rw [reduceList_length_eq]
            change r0 + rj j = r0
            omega
          set M0 := cs0.foldr (fun c acc => Nat.lcm c.2 acc) 1
          have hcopM0 : Nat.Coprime p M0 := list_lcm_coprime hp (fun c hc => by
            simpa [cs0] using (List.mem_filter.mp hc).2)
          have hbez : (p : ℤ) * Nat.gcdA p M0 ≡ 1 [ZMOD M0] := by
            have h1 : (Nat.gcd p M0 : ℤ) = (p : ℤ) * Nat.gcdA p M0 + (M0 : ℤ) * Nat.gcdB p M0 :=
              Nat.gcd_eq_gcd_ab p M0
            rw [hcopM0.gcd_eq_one, Nat.cast_one] at h1
            rw [Int.modEq_iff_dvd]
            exact ⟨Nat.gcdB p M0, by omega⟩
          let y : ℤ := (z₀ - j) * Nat.gcdA p M0
          have hy_mod : (j : ℤ) + (p : ℤ) * y ≡ z₀ [ZMOD M0] := by
            have h1 : (p : ℤ) * y = (z₀ - j) * ((p : ℤ) * Nat.gcdA p M0) := by
              dsimp [y]; rw [Int.mul_left_comm]
            have h2 : (z₀ - j) * ((p : ℤ) * Nat.gcdA p M0) ≡ (z₀ - j) * 1 [ZMOD M0] :=
              hbez.mul_left (z₀ - j)
            have h3 : (p : ℤ) * y ≡ z₀ - j [ZMOD M0] := by simpa [h1] using h2
            simpa [add_sub_cancel] using h3.add_left (j : ℤ)
          have hy_uncov : Uncovered (reduceList cs p j) y := by
            rw [uncovered_reduceList_iff hp]
            intro c hc hmod
            by_cases hdvd : p ∣ c.2
            · have hmodp : (j : ℤ) + (p : ℤ) * y ≡ c.1 [ZMOD p] :=
                hmod.of_dvd (Int.ofNat_dvd.mpr hdvd)
              have hjp : (j : ℤ) + (p : ℤ) * y ≡ (j : ℤ) [ZMOD p] := by
                rw [Int.modEq_iff_dvd]; exact ⟨-y, by rw [Int.mul_neg]; omega⟩
              have hcj : c.1 ≡ (j : ℤ) [ZMOD p] := hmodp.symm.trans hjp
              have hmem : c ∈ cs.filter (fun x => p ∣ x.2 ∧ x.1 ≡ (j : ℤ) [ZMOD p]) := by
                rw [List.mem_filter]; exact ⟨hc, by simp [hdvd, hcj]⟩
              have hpos : 0 < rj j := List.length_pos_of_mem hmem
              omega
            · have hmem0 : c ∈ cs0 := by
                rw [List.mem_filter]; exact ⟨hc, by simp [hdvd]⟩
              have hdvdM0 : c.2 ∣ M0 := dvd_list_lcm hmem0
              have hz_eq : (j : ℤ) + (p : ℤ) * y ≡ z₀ [ZMOD c.2] :=
                hy_mod.of_dvd (Int.ofNat_dvd.mpr hdvdM0)
              exact hz₀ c hc (hz_eq.symm.trans hmod)
          have hrec := ih L' hL'lt hL'pos (reduceList cs p j)
            (reduceList_pos_dvd hp hcs' j) ⟨y, hy_uncov⟩
          rwa [hred_len] at hrec
        have hsum_zero : (p - T.card) * L' ≤
            2 ^ r0 * ∑ j ∈ Finset.range p, uncoveredCount (reduceList cs p j) L' := by
          calc (p - T.card) * L'
              = ∑ _j ∈ (Finset.range p).filter (fun j => rj j = 0), L' := by
                rw [Finset.sum_const_nat (fun _ _ => rfl), hnotT_card]
            _ ≤ ∑ j ∈ (Finset.range p).filter (fun j => rj j = 0),
                  2 ^ r0 * uncoveredCount (reduceList cs p j) L' :=
                Finset.sum_le_sum hbound_zero
            _ = 2 ^ r0 * ∑ j ∈ (Finset.range p).filter (fun j => rj j = 0),
                  uncoveredCount (reduceList cs p j) L' := by
                rw [← Finset.mul_sum]
            _ ≤ 2 ^ r0 * ∑ j ∈ Finset.range p, uncoveredCount (reduceList cs p j) L' := by
                apply Nat.mul_le_mul_left
                exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have hT_le_sum : T.card ≤ ∑ j ∈ Finset.range p, rj j := by
          calc T.card = ∑ _j ∈ T, 1 := by simp
            _ ≤ ∑ j ∈ T, rj j := Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
            _ ≤ ∑ j ∈ Finset.range p, rj j :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have hp_le : p ≤ 2 ^ T.card * (p - T.card) := by
          have h1 : T.card + 1 ≤ 2 ^ T.card := Nat.lt_two_pow_self
          have h2 : 1 ≤ p - T.card := by omega
          have h3 : T.card ≤ T.card * (p - T.card) := by
            simpa using Nat.mul_le_mul_left T.card h2
          calc p = T.card + (p - T.card) := by omega
            _ ≤ T.card * (p - T.card) + 1 * (p - T.card) := by omega
            _ = (T.card + 1) * (p - T.card) := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ 2 ^ T.card * (p - T.card) := Nat.mul_le_mul_right _ h1
        calc p * L'
            ≤ (2 ^ T.card * (p - T.card)) * L' := Nat.mul_le_mul_right L' hp_le
          _ = 2 ^ T.card * ((p - T.card) * L') := Nat.mul_assoc _ _ _
          _ ≤ 2 ^ T.card * (2 ^ r0 * ∑ j ∈ Finset.range p, uncoveredCount (reduceList cs p j) L') :=
              Nat.mul_le_mul_left _ hsum_zero
          _ = 2 ^ (r0 + T.card) * ∑ j ∈ Finset.range p, uncoveredCount (reduceList cs p j) L' := by
              rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm]
          _ ≤ 2 ^ cs.length * ∑ j ∈ Finset.range p, uncoveredCount (reduceList cs p j) L' := by
              apply Nat.mul_le_mul_right
              exact Nat.pow_le_pow_right (by omega) (by omega)
      · have hT_eq : T.card = p := by
          have hle : T.card ≤ p := by
            simpa using Finset.card_le_card (Finset.filter_subset (fun j => 0 < rj j) (Finset.range p))
          omega
        have hall_pos : ∀ j ∈ Finset.range p, 1 ≤ rj j := by
          have hTeq : T = Finset.range p := Finset.eq_of_subset_of_card_le
            (Finset.filter_subset _ _) (by rw [Finset.card_range, hT_eq])
          intro j hj
          rw [← hTeq] at hj
          exact (Finset.mem_filter.mp hj).2
        have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
        let j0 : ℕ := (z₀ % (p : ℤ)).toNat
        have hj0_lt : j0 < p := by
          have h1 : 0 ≤ z₀ % (p : ℤ) := Int.emod_nonneg z₀ (ne_of_gt hpz)
          have h2 : z₀ % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos z₀ hpz
          omega
        have hj0_mem : j0 ∈ Finset.range p := Finset.mem_range.mpr hj0_lt
        let y0 : ℤ := z₀ / (p : ℤ)
        have hz0_eq : (j0 : ℤ) + (p : ℤ) * y0 = z₀ := by
          have hcast : (j0 : ℤ) = z₀ % (p : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg z₀ (ne_of_gt hpz))
          rw [hcast]
          have := Int.emod_add_mul_ediv z₀ (p : ℤ)
          omega
        have hy0_uncov : Uncovered (reduceList cs p j0) y0 := by
          rw [uncovered_reduceList_iff hp, hz0_eq]
          exact hz₀
        have hrec := ih L' hL'lt hL'pos (reduceList cs p j0)
          (reduceList_pos_dvd hp hcs' j0) ⟨y0, hy0_uncov⟩
        rw [reduceList_length_eq] at hrec
        change L' ≤ 2 ^ (r0 + rj j0) * uncoveredCount (reduceList cs p j0) L' at hrec
        have hj0_le_sum : rj j0 ≤ ∑ j ∈ Finset.range p, rj j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj0_mem
        have hsum_rest : p - 1 ≤ (∑ j ∈ Finset.range p, rj j) - rj j0 := by
          have hsplit := Finset.add_sum_erase (Finset.range p) rj hj0_mem
          have hge : ((Finset.range p).erase j0).card ≤ ∑ j ∈ (Finset.range p).erase j0, rj j := by
            calc ((Finset.range p).erase j0).card
                = ∑ _j ∈ (Finset.range p).erase j0, 1 := by simp
              _ ≤ ∑ j ∈ (Finset.range p).erase j0, rj j :=
                  Finset.sum_le_sum (fun j hj => hall_pos j (Finset.mem_of_mem_erase hj))
          rw [Finset.card_erase_of_mem hj0_mem, Finset.card_range] at hge
          omega
        have hp_le_pow : p ≤ 2 ^ (p - 1) := by
          have h1 : (p - 1) + 1 ≤ 2 ^ (p - 1) := Nat.lt_two_pow_self
          have hp2 : 1 ≤ p := hp.pos
          omega
        have hterm_le : uncoveredCount (reduceList cs p j0) L' ≤
            ∑ j ∈ Finset.range p, uncoveredCount (reduceList cs p j) L' :=
          Finset.single_le_sum (f := fun j => uncoveredCount (reduceList cs p j) L')
            (fun _ _ => Nat.zero_le _) hj0_mem
        calc p * L'
            ≤ 2 ^ (p - 1) * L' := Nat.mul_le_mul_right L' hp_le_pow
          _ ≤ 2 ^ (p - 1) * (2 ^ (r0 + rj j0) * uncoveredCount (reduceList cs p j0) L') :=
              Nat.mul_le_mul_left _ hrec
          _ = 2 ^ (r0 + rj j0 + (p - 1)) * uncoveredCount (reduceList cs p j0) L' := by
              rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (p - 1)]
          _ ≤ 2 ^ cs.length * ∑ j ∈ Finset.range p, uncoveredCount (reduceList cs p j) L' := by
              apply Nat.mul_le_mul
              · exact Nat.pow_le_pow_right (by omega) (by omega)
              · exact hterm_le

private lemma card_range_filter_modEq_le {n L : ℕ} (hn : 0 < n) (hdvd : n ∣ L) (a : ℤ) :
    ((Finset.range L).filter (fun z : ℕ => (z : ℤ) ≡ a [ZMOD n])).card ≤ L / n := by
  have hle : ((Finset.range L).filter (fun z : ℕ => (z : ℤ) ≡ a [ZMOD n])).card ≤
      (Finset.range (L / n)).card := by
    refine Finset.card_le_card_of_injOn (fun z => z / n) ?_ ?_
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hz ⊢
      have hL : L = n * (L / n) := (Nat.mul_div_cancel' hdvd).symm
      rw [Nat.div_lt_iff_lt_mul hn]
      rw [Nat.mul_comm]
      omega
    · intro z₁ hz₁ z₂ hz₂ hdiv
      dsimp only at hdiv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hz₁ hz₂
      have hmod : (z₁ : ℤ) ≡ (z₂ : ℤ) [ZMOD n] := hz₁.2.trans hz₂.2.symm
      have hmodN : z₁ % n = z₂ % n := Int.natCast_modEq_iff.mp hmod
      rw [← Nat.div_add_mod z₁ n, ← Nat.div_add_mod z₂ n, hdiv, hmodN]
  simpa using hle

end SimpsonProof

/--
Simpson [Si85] proved $n_k\leq 2^{k-1}$.

Here $n_k$ is the largest element of an irreducible covering set of size $k$. The bound follows
from Simpson's theorem [Si85] (see [BBMST24, Theorem 2.4]), as stated in [BBMST24, Section 1].
-/
theorem erdos_1189.variants.simpson (M : Finset ℕ) (hM : IsIrreducibleCoveringSet M) :
    ∀ n ∈ M, n ≤ 2 ^ (M.card - 1) := by
  rcases hM with ⟨⟨hgt1, a, hcov⟩, hirr⟩
  intro n hn
  have hssub : M.erase n ⊂ M := Finset.erase_ssubset hn
  have hnotcov : ¬ IsCoveringSet (M.erase n) := hirr (M.erase n) hssub
  have hgt1' : ∀ m ∈ M.erase n, 1 < m := fun m hm => hgt1 m (Finset.mem_of_mem_erase hm)
  have hex_uncov : ∃ z : ℤ, ∀ m ∈ M.erase n, ¬ (z ≡ a m [ZMOD m]) := by
    by_contra h
    push Not at h
    exact hnotcov ⟨hgt1', a, h⟩
  let cs : List (ℤ × ℕ) := (M.erase n).toList.map (fun m => (a m, m))
  have hcs_len : cs.length = M.card - 1 := by
    simp [cs, Finset.card_erase_of_mem hn]
  have hcs_uncov : ∃ z : ℤ, Uncovered cs z := by
    rcases hex_uncov with ⟨z, hz⟩
    refine ⟨z, fun c hc => ?_⟩
    rcases List.mem_map.mp hc with ⟨m, hm, rfl⟩
    exact hz m (Finset.mem_toList.mp hm)
  let L : ℕ := M.toList.foldr Nat.lcm 1
  have hL_pos : 0 < L :=
    foldr_lcm_pos (fun m hm => by have := hgt1 m (Finset.mem_toList.mp hm); omega)
  have hcs_dvd : ∀ c ∈ cs, 0 < c.2 ∧ c.2 ∣ L := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨m, hm, rfl⟩
    have hmM : m ∈ M := Finset.mem_of_mem_erase (Finset.mem_toList.mp hm)
    exact ⟨by have := hgt1 m hmM; omega, dvd_foldr_lcm (Finset.mem_toList.mpr hmM)⟩
  have hsimpson : L ≤ 2 ^ cs.length * uncoveredCount cs L :=
    simpson_count_lemma L hL_pos cs hcs_dvd hcs_uncov
  have hsub : (Finset.range L).filter (fun z : ℕ => Uncovered cs z) ⊆
      (Finset.range L).filter (fun z : ℕ => (z : ℤ) ≡ a n [ZMOD n]) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_range] at hz ⊢
    refine ⟨hz.1, ?_⟩
    rcases hcov z with ⟨m, hmM, hmod⟩
    by_cases hmn : m = n
    · rwa [← hmn]
    · have hm_er : m ∈ M.erase n := Finset.mem_erase.mpr ⟨hmn, hmM⟩
      have hmem_cs : (a m, m) ∈ cs := List.mem_map.mpr ⟨m, Finset.mem_toList.mpr hm_er, rfl⟩
      exact False.elim (hz.2 (a m, m) hmem_cs hmod)
  have hn_dvd : n ∣ L := dvd_foldr_lcm (Finset.mem_toList.mpr hn)
  have hcnt_le : uncoveredCount cs L ≤ L / n :=
    le_trans (Finset.card_le_card hsub)
      (card_range_filter_modEq_le (by have := hgt1 n hn; omega) hn_dvd (a n))
  have hmul_le : n * uncoveredCount cs L ≤ L := by
    calc n * uncoveredCount cs L ≤ n * (L / n) := Nat.mul_le_mul_left n hcnt_le
      _ = L := Nat.mul_div_cancel' hn_dvd
  have hcnt_pos : 0 < uncoveredCount cs L := by
    by_contra h0
    have hzero : uncoveredCount cs L = 0 := by omega
    rw [hzero, Nat.mul_zero] at hsimpson
    omega
  rw [hcs_len] at hsimpson
  have hcomb : n * uncoveredCount cs L ≤ 2 ^ (M.card - 1) * uncoveredCount cs L :=
    le_trans hmul_le hsimpson
  exact Nat.le_of_mul_le_mul_right hcomb hcnt_pos

end Erdos1189

#print axioms Erdos1189.erdos_1189.variants.simpson
