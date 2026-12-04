/-!
# Erdos 272 — Unconditional `Finset Int` Formalization of Lemma X and Lemma M
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: SAAT-mahokardas1-202612040405 | Topic: KONU-3-LEAN4-META-DENETIM

## What This File Proves
1. `card_threeAPs_le`: For every finite integer set `B : Finset Int`, `(threeAPs B).card <= count3AP B.card`,
   proved unconditionally via an explicit 2-block injection through `B.orderEmbOfFin rfl` (no `h3` hypothesis).
2. `card_fourAPs_le`: For every finite integer set `B : Finset Int`, `(fourAPs B).card <= count4AP B.card`,
   proved unconditionally via an explicit 3-block injection through `B.orderEmbOfFin rfl` (no `h4` hypothesis).
3. `lemma_X_kappa_ge_kappaAP`: For every finite integer set `B : Finset Int`, `kappaAP B.card <= kappa B`.
4. `lemma_M_superset_kAP`: If `P ⊆ B`, `isKAP P k`, and `6 <= k`, then `kappaAP k <= kappa B`.

## What This File Does NOT Prove
- Does NOT prove the full Erdos #272 conjecture `|F| <= B(N)` for general star-free `H_6` families.
- Does NOT formalize the equality characterization `kappa B = kappaAP 6 <-> B is a 7-AP` on `Finset Int`
  or the relative endpoint increment `g_q(B, P) >= 0` directly on `Finset Int`.
- Zero `sorry`, zero `decide`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod

namespace Erdos272FinsetInt

/-- Triangular number `C(n, 2) = n * (n - 1) / 2`. -/
def choose2 (n : Nat) : Nat :=
  n * (n - 1) / 2

/-- Number of 3-term APs inside a `k`-term AP. -/
def count3AP : Nat → Nat
  | 0 => 0
  | k + 1 => count3AP k + k / 2

/-- Number of 4-term APs inside a `k`-term AP. -/
def count4AP : Nat → Nat
  | 0 => 0
  | k + 1 => count4AP k + k / 3

/-- `kappa` of a `k`-term AP. -/
def kappaAP (k : Nat) : Int :=
  1 - (k : Int) + (choose2 k : Int) - (count3AP k : Int) - (count4AP k : Int)

/-- Finite set of strictly increasing 3-term APs `(x, y, z)` in `B : Finset Int`. -/
def threeAPs (B : Finset Int) : Finset (Int × Int × Int) :=
  (B ×ˢ B ×ˢ B).filter fun t =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.1 - t.1 = t.2.2 - t.2.1

/-- Finite set of strictly increasing 4-term APs `(w, x, y, z)` in `B : Finset Int`. -/
def fourAPs (B : Finset Int) : Finset (Int × Int × Int × Int) :=
  (B ×ˢ B ×ˢ B ×ˢ B).filter fun t =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 ∧
    t.2.1 - t.1 = t.2.2.1 - t.2.1 ∧ t.2.2.1 - t.2.1 = t.2.2.2 - t.2.2.1

/-- `kappa` functional directly on a finite integer set `B : Finset Int`. -/
def kappa (B : Finset Int) : Int :=
  1 - (B.card : Int) + (choose2 B.card : Int) - ((threeAPs B).card : Int) - ((fourAPs B).card : Int)

/-- `P` is a `k`-term arithmetic progression in `Int` with positive common difference. -/
def isKAP (P : Finset Int) (k : Nat) : Prop :=
  ∃ (a d : Int), 0 < d ∧ P = (Finset.range k).image (fun i : Nat => a + (i : Int) * d)

private theorem choose2_succ (n : Nat) : choose2 (n + 1) = choose2 n + n := by
  unfold choose2
  cases n with
  | zero => rfl
  | succ k =>
    have h1 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
      rw [Nat.mul_comm (k + 2) (k + 1)]
      calc (k + 1) * (k + 2) = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
        _ = (k + 1) * k + 2 * (k + 1) := by rw [Nat.mul_comm (k + 1) 2]
    have hsub1 : k + 1 + 1 - 1 = k + 1 := by omega
    have hsub2 : k + 1 - 1 = k := by omega
    rw [hsub1, hsub2, h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

theorem two_block_eq_count3AP (m : Nat) :
    choose2 (m / 2) + choose2 ((m + 1) / 2) = count3AP m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [count3AP]
    have hcs := choose2_succ (k / 2)
    by_cases hpar : k % 2 = 0
    · have h1 : (k + 1) / 2 = k / 2 := by omega
      have h2 : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
      rw [h1, h2]
      rw [h1] at ih
      omega
    · have h1 : (k + 1) / 2 = k / 2 + 1 := by omega
      have h2 : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
      rw [h1, h2]
      rw [h1] at ih
      omega

theorem three_block_eq_count4AP (m : Nat) :
    choose2 ((m + 2) / 3) + choose2 ((m + 1) / 3) + choose2 (m / 3) = count4AP m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [count4AP]
    have hcs := choose2_succ (k / 3)
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have ha : (k + 1 + 2) / 3 = k / 3 + 1 := by omega
      have hb : (k + 1 + 1) / 3 = k / 3 := by omega
      have hc : (k + 1) / 3 = k / 3 := by omega
      have ha0 : (k + 2) / 3 = k / 3 := by omega
      have hb0 : (k + 1) / 3 = k / 3 := by omega
      rw [ha, hb, hc]
      rw [ha0, hb0] at ih
      omega
    · have ha : (k + 1 + 2) / 3 = k / 3 + 1 := by omega
      have hb : (k + 1 + 1) / 3 = k / 3 + 1 := by omega
      have hc : (k + 1) / 3 = k / 3 := by omega
      have ha0 : (k + 2) / 3 = k / 3 + 1 := by omega
      have hb0 : (k + 1) / 3 = k / 3 := by omega
      rw [ha, hb, hc]
      rw [ha0, hb0] at ih
      omega
    · have ha : (k + 1 + 2) / 3 = k / 3 + 1 := by omega
      have hb : (k + 1 + 1) / 3 = k / 3 + 1 := by omega
      have hc : (k + 1) / 3 = k / 3 + 1 := by omega
      have ha0 : (k + 2) / 3 = k / 3 + 1 := by omega
      have hb0 : (k + 1) / 3 = k / 3 + 1 := by omega
      rw [ha, hb, hc]
      rw [ha0, hb0] at ih
      omega

/-- Ordered pairs `(a, b)` with `lo <= a < b < hi`. -/
def pairsInBlock (lo hi : Nat) : Finset (Nat × Nat) :=
  ((Finset.range hi) ×ˢ (Finset.range hi)).filter fun p => lo ≤ p.1 ∧ p.1 < p.2

private theorem pairsInBlock_card (lo n : Nat) :
    (pairsInBlock lo (lo + n)).card = choose2 n := by
  induction n with
  | zero =>
    have h0 : pairsInBlock lo (lo + 0) = ∅ := by
      ext ⟨a, b⟩
      simp only [pairsInBlock, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.notMem_empty, iff_false]
      omega
    rw [h0]
    rfl
  | succ k ih =>
    have hunion : pairsInBlock lo (lo + (k + 1)) =
        pairsInBlock lo (lo + k) ∪ (Finset.range k).image (fun i => (lo + i, lo + k)) := by
      ext ⟨a, b⟩
      simp only [pairsInBlock, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range, Prod.mk.injEq]
      constructor
      · intro ⟨⟨ha, hb⟩, hloa, hab⟩
        by_cases hbk : b < lo + k
        · left; exact ⟨⟨by omega, hbk⟩, hloa, hab⟩
        · right; exact ⟨a - lo, by omega, by omega, by omega⟩
      · intro h
        rcases h with ⟨⟨ha, hb⟩, hloa, hab⟩ | ⟨i, hik, ha, hb⟩
        · exact ⟨⟨by omega, by omega⟩, hloa, hab⟩
        · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    have hdisj : Disjoint (pairsInBlock lo (lo + k))
        ((Finset.range k).image (fun i => (lo + i, lo + k))) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [pairsInBlock, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
      simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
      rcases h2 with ⟨i, _, _, hb⟩
      omega
    have hinj : Function.Injective (fun i : Nat => (lo + i, lo + k)) := by
      intro i j hij
      simp only [Prod.mk.injEq] at hij
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injective _ hinj,
      Finset.card_range, choose2_succ]

/-- Index-space 3-APs inside `B` via `B.orderEmbOfFin rfl`. -/
def threeAPIdx (B : Finset Int) : Finset (Fin B.card × Fin B.card × Fin B.card) :=
  let e := B.orderEmbOfFin rfl
  (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter fun t =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ e t.2.1 - e t.1 = e t.2.2 - e t.2.1

/-- 2-block map for 3-AP indices with cut `h`. -/
def map3AP (m h : Nat) (t : Fin m × Fin m × Fin m) : Nat × Nat :=
  if t.2.1.val < h then (t.1.val, t.2.1.val) else (t.2.1.val, t.2.2.val)

/-- **Theorem 1 (Unconditional 3-AP Upper Bound on `Finset Int`)**:
    `(threeAPs B).card <= count3AP B.card`, with zero hypotheses. -/
theorem card_threeAPs_le (B : Finset Int) : (threeAPs B).card ≤ count3AP B.card := by
  let e : Fin B.card ↪o Int := B.orderEmbOfFin rfl
  have himg : threeAPs B = (threeAPIdx B).image (fun t => (e t.1, e t.2.1, e t.2.2)) := by
    ext ⟨x, y, z⟩
    simp only [threeAPs, threeAPIdx, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and]
    constructor
    · intro ⟨⟨hx, hy, hz⟩, hxy, hyz, hap⟩
      have hx' : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
      have hy' : y ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hy
      have hz' : z ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hz
      rcases hx' with ⟨i, rfl⟩
      rcases hy' with ⟨j, rfl⟩
      rcases hz' with ⟨k, rfl⟩
      exact ⟨(i, j, k), ⟨e.lt_iff_lt.mp hxy, e.lt_iff_lt.mp hyz, hap⟩, rfl⟩
    · intro ⟨⟨i, j, k⟩, ⟨hij, hjk, hap⟩, hxyz⟩
      simp only [Prod.mk.injEq] at hxyz
      rcases hxyz with ⟨rfl, rfl, rfl⟩
      exact ⟨⟨Finset.orderEmbOfFin_mem B rfl i, Finset.orderEmbOfFin_mem B rfl j,
        Finset.orderEmbOfFin_mem B rfl k⟩, e.strictMono hij, e.strictMono hjk, hap⟩
  have hle1 : (threeAPs B).card ≤ (threeAPIdx B).card := by
    rw [himg]
    exact Finset.card_image_le
  set h := B.card / 2
  let target := pairsInBlock 0 h ∪ pairsInBlock h B.card
  have hmaps : Set.MapsTo (map3AP B.card h) ↑(threeAPIdx B) ↑target := by
    intro ⟨i, j, k⟩ ht
    simp only [Finset.mem_coe, threeAPIdx, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at ht
    rcases ht with ⟨hij, hjk, _⟩
    have hij' : i.val < j.val := hij
    have hjk' : j.val < k.val := hjk
    have hklt : k.val < B.card := k.isLt
    simp only [Finset.mem_coe, map3AP, target, Finset.mem_union, pairsInBlock,
      Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    by_cases hlt : j.val < h
    · simp only [hlt, ite_true]
      left
      exact ⟨⟨by omega, trivial⟩, Nat.zero_le _, hij'⟩
    · simp only [hlt, ite_false]
      right
      exact ⟨⟨by omega, hklt⟩, by omega, hjk'⟩
  have hinj : Set.InjOn (map3AP B.card h) ↑(threeAPIdx B) := by
    intro ⟨i1, j1, k1⟩ h1 ⟨i2, j2, k2⟩ h2 heq
    simp only [Finset.mem_coe, threeAPIdx, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨hij1, hjk1, hap1⟩
    rcases h2 with ⟨hij2, hjk2, hap2⟩
    have hij1' : i1.val < j1.val := hij1
    have hjk1' : j1.val < k1.val := hjk1
    have hij2' : i2.val < j2.val := hij2
    have hjk2' : j2.val < k2.val := hjk2
    simp only [map3AP] at heq
    by_cases c1 : j1.val < h <;> by_cases c2 : j2.val < h
    · simp only [c1, c2, ite_true, Prod.mk.injEq] at heq
      have hi : i1 = i2 := Fin.ext heq.1
      have hj : j1 = j2 := Fin.ext heq.2
      subst hi; subst hj
      have hk_e : e k1 = e k2 := by
        have ha1 : e j1 - e i1 = e k1 - e j1 := hap1
        have ha2 : e j1 - e i1 = e k2 - e j1 := hap2
        omega
      have hk : k1 = k2 := e.injective hk_e
      subst hk; rfl
    · simp only [c1, c2, ite_true, ite_false, Prod.mk.injEq] at heq; omega
    · simp only [c1, c2, ite_false, ite_true, Prod.mk.injEq] at heq; omega
    · simp only [c1, c2, ite_false, Prod.mk.injEq] at heq
      have hj : j1 = j2 := Fin.ext heq.1
      have hk : k1 = k2 := Fin.ext heq.2
      subst hj; subst hk
      have hi_e : e i1 = e i2 := by
        have ha1 : e j1 - e i1 = e k1 - e j1 := hap1
        have ha2 : e j1 - e i2 = e k1 - e j1 := hap2
        omega
      have hi : i1 = i2 := e.injective hi_e
      subst hi; rfl
  have hle2 : (threeAPIdx B).card ≤ target.card :=
    Finset.card_le_card_of_injOn (map3AP B.card h) hmaps hinj
  have hdisj : Disjoint (pairsInBlock 0 h) (pairsInBlock h B.card) := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [pairsInBlock, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
    omega
  have hcard_t : target.card = count3AP B.card := by
    dsimp only [target]
    rw [Finset.card_union_of_disjoint hdisj]
    have hc1 : (pairsInBlock 0 h).card = choose2 h := by
      simpa using pairsInBlock_card 0 h
    have hm_eq : B.card = h + (B.card + 1) / 2 := by omega
    have hc2 : (pairsInBlock h B.card).card = choose2 ((B.card + 1) / 2) := by
      conv_lhs => rw [hm_eq]
      exact pairsInBlock_card h ((B.card + 1) / 2)
    rw [hc1, hc2, two_block_eq_count3AP]
  omega

/-- Index-space 4-APs inside `B` via `B.orderEmbOfFin rfl`. -/
def fourAPIdx (B : Finset Int) : Finset (Fin B.card × Fin B.card × Fin B.card × Fin B.card) :=
  let e := B.orderEmbOfFin rfl
  (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter fun t =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 ∧
    e t.2.1 - e t.1 = e t.2.2.1 - e t.2.1 ∧
    e t.2.2.1 - e t.2.1 = e t.2.2.2 - e t.2.2.1

/-- 3-block map for 4-AP indices with cuts `p` and `p + q`. -/
def map4AP (m p q : Nat) (t : Fin m × Fin m × Fin m × Fin m) : Nat × Nat :=
  if t.2.1.val < p then (t.1.val, t.2.1.val)
  else if p + q ≤ t.2.2.1.val then (t.2.2.1.val, t.2.2.2.val)
  else (t.2.1.val, t.2.2.1.val)

/-- **Theorem 2 (Unconditional 4-AP Upper Bound on `Finset Int`)**:
    `(fourAPs B).card <= count4AP B.card`, with zero hypotheses. -/
theorem card_fourAPs_le (B : Finset Int) : (fourAPs B).card ≤ count4AP B.card := by
  let e : Fin B.card ↪o Int := B.orderEmbOfFin rfl
  have himg : fourAPs B = (fourAPIdx B).image (fun t => (e t.1, e t.2.1, e t.2.2.1, e t.2.2.2)) := by
    ext ⟨w, x, y, z⟩
    simp only [fourAPs, fourAPIdx, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and]
    constructor
    · intro ⟨⟨hw, hx, hy, hz⟩, hwx, hxy, hyz, hap1, hap2⟩
      have hw' : w ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hw
      have hx' : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
      have hy' : y ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hy
      have hz' : z ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hz
      rcases hw' with ⟨i, rfl⟩
      rcases hx' with ⟨j, rfl⟩
      rcases hy' with ⟨k, rfl⟩
      rcases hz' with ⟨l, rfl⟩
      exact ⟨(i, j, k, l), ⟨e.lt_iff_lt.mp hwx, e.lt_iff_lt.mp hxy, e.lt_iff_lt.mp hyz,
        hap1, hap2⟩, rfl⟩
    · intro ⟨⟨i, j, k, l⟩, ⟨hij, hjk, hkl, hap1, hap2⟩, hwxyz⟩
      simp only [Prod.mk.injEq] at hwxyz
      rcases hwxyz with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨⟨Finset.orderEmbOfFin_mem B rfl i, Finset.orderEmbOfFin_mem B rfl j,
        Finset.orderEmbOfFin_mem B rfl k, Finset.orderEmbOfFin_mem B rfl l⟩,
        e.strictMono hij, e.strictMono hjk, e.strictMono hkl, hap1, hap2⟩
  have hle1 : (fourAPs B).card ≤ (fourAPIdx B).card := by
    rw [himg]
    exact Finset.card_image_le
  set p := (B.card + 2) / 3
  set q := (B.card + 1) / 3
  let target := pairsInBlock 0 p ∪ pairsInBlock p (p + q) ∪ pairsInBlock (p + q) B.card
  have hmaps : Set.MapsTo (map4AP B.card p q) ↑(fourAPIdx B) ↑target := by
    intro ⟨i, j, k, l⟩ ht
    simp only [Finset.mem_coe, fourAPIdx, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at ht
    rcases ht with ⟨hij, hjk, hkl, _, _⟩
    have hij' : i.val < j.val := hij
    have hjk' : j.val < k.val := hjk
    have hkl' : k.val < l.val := hkl
    have hllt : l.val < B.card := l.isLt
    simp only [Finset.mem_coe, map4AP, target, Finset.mem_union, pairsInBlock,
      Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    by_cases c1 : j.val < p
    · simp only [c1, ite_true]
      left; left
      exact ⟨⟨by omega, trivial⟩, Nat.zero_le _, hij'⟩
    · by_cases c2 : p + q ≤ k.val
      · simp only [c1, c2, ite_false, ite_true]
        right
        exact ⟨⟨by omega, hllt⟩, trivial, hkl'⟩
      · simp only [c1, c2, ite_false]
        left; right
        exact ⟨⟨by omega, by omega⟩, by omega, hjk'⟩
  have hinj : Set.InjOn (map4AP B.card p q) ↑(fourAPIdx B) := by
    intro ⟨i1, j1, k1, l1⟩ h1 ⟨i2, j2, k2, l2⟩ h2 heq
    simp only [Finset.mem_coe, fourAPIdx, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨hij1, hjk1, hkl1, hap1a, hap1b⟩
    rcases h2 with ⟨hij2, hjk2, hkl2, hap2a, hap2b⟩
    have hij1' : i1.val < j1.val := hij1
    have hjk1' : j1.val < k1.val := hjk1
    have hkl1' : k1.val < l1.val := hkl1
    have hij2' : i2.val < j2.val := hij2
    have hjk2' : j2.val < k2.val := hjk2
    have hkl2' : k2.val < l2.val := hkl2
    simp only [map4AP] at heq
    by_cases c1 : j1.val < p <;> by_cases c2 : j2.val < p
    · simp only [c1, c2, ite_true, Prod.mk.injEq] at heq
      have hi : i1 = i2 := Fin.ext heq.1
      have hj : j1 = j2 := Fin.ext heq.2
      subst hi; subst hj
      have hk_e : e k1 = e k2 := by
        have ha1 : e j1 - e i1 = e k1 - e j1 := hap1a
        have ha2 : e j1 - e i1 = e k2 - e j1 := hap2a
        omega
      have hk : k1 = k2 := e.injective hk_e
      subst hk
      have hl_e : e l1 = e l2 := by
        have hb1 : e k1 - e j1 = e l1 - e k1 := hap1b
        have hb2 : e k1 - e j1 = e l2 - e k1 := hap2b
        omega
      have hl : l1 = l2 := e.injective hl_e
      subst hl; rfl
    · by_cases d2 : p + q ≤ k2.val
      · simp only [c1, c2, d2, ite_true, ite_false, Prod.mk.injEq] at heq; omega
      · simp only [c1, c2, d2, ite_true, ite_false, Prod.mk.injEq] at heq; omega
    · by_cases d1 : p + q ≤ k1.val
      · simp only [c1, c2, d1, ite_true, ite_false, Prod.mk.injEq] at heq; omega
      · simp only [c1, c2, d1, ite_true, ite_false, Prod.mk.injEq] at heq; omega
    · by_cases d1 : p + q ≤ k1.val <;> by_cases d2 : p + q ≤ k2.val
      · simp only [c1, c2, d1, d2, ite_false, ite_true, Prod.mk.injEq] at heq
        have hk : k1 = k2 := Fin.ext heq.1
        have hl : l1 = l2 := Fin.ext heq.2
        subst hk; subst hl
        have hj_e : e j1 = e j2 := by
          have hb1 : e k1 - e j1 = e l1 - e k1 := hap1b
          have hb2 : e k1 - e j2 = e l1 - e k1 := hap2b
          omega
        have hj : j1 = j2 := e.injective hj_e
        subst hj
        have hi_e : e i1 = e i2 := by
          have ha1 : e j1 - e i1 = e k1 - e j1 := hap1a
          have ha2 : e j1 - e i2 = e k1 - e j1 := hap2a
          omega
        have hi : i1 = i2 := e.injective hi_e
        subst hi; rfl
      · simp only [c1, c2, d1, d2, ite_false, ite_true, Prod.mk.injEq] at heq; omega
      · simp only [c1, c2, d1, d2, ite_false, ite_true, Prod.mk.injEq] at heq; omega
      · simp only [c1, c2, d1, d2, ite_false, Prod.mk.injEq] at heq
        have hj : j1 = j2 := Fin.ext heq.1
        have hk : k1 = k2 := Fin.ext heq.2
        subst hj; subst hk
        have hi_e : e i1 = e i2 := by
          have ha1 : e j1 - e i1 = e k1 - e j1 := hap1a
          have ha2 : e j1 - e i2 = e k1 - e j1 := hap2a
          omega
        have hi : i1 = i2 := e.injective hi_e
        have hl_e : e l1 = e l2 := by
          have hb1 : e k1 - e j1 = e l1 - e k1 := hap1b
          have hb2 : e k1 - e j1 = e l2 - e k1 := hap2b
          omega
        have hl : l1 = l2 := e.injective hl_e
        subst hi; subst hl; rfl
  have hle2 : (fourAPIdx B).card ≤ target.card :=
    Finset.card_le_card_of_injOn (map4AP B.card p q) hmaps hinj
  have hdisj12 : Disjoint (pairsInBlock 0 p) (pairsInBlock p (p + q)) := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [pairsInBlock, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
    omega
  have hdisj12_3 : Disjoint (pairsInBlock 0 p ∪ pairsInBlock p (p + q)) (pairsInBlock (p + q) B.card) := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_union, pairsInBlock, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at h1 h2
    rcases h1 with h1a | h1b <;> omega
  have hcard_t : target.card = count4AP B.card := by
    dsimp only [target]
    rw [Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12]
    have hc1 : (pairsInBlock 0 p).card = choose2 p := by
      simpa using pairsInBlock_card 0 p
    have hc2 : (pairsInBlock p (p + q)).card = choose2 q :=
      pairsInBlock_card p q
    have hm_eq : B.card = (p + q) + B.card / 3 := by omega
    have hc3 : (pairsInBlock (p + q) B.card).card = choose2 (B.card / 3) := by
      conv_lhs => rw [hm_eq]
      exact pairsInBlock_card (p + q) (B.card / 3)
    rw [hc1, hc2, hc3, three_block_eq_count4AP]
  omega

/-- **Theorem 3 (Real Lemma X on `Finset Int`)**:
    For every finite set `B : Finset Int`, `kappaAP B.card <= kappa B`. -/
theorem lemma_X_kappa_ge_kappaAP (B : Finset Int) : kappaAP B.card ≤ kappa B := by
  unfold kappaAP kappa
  have h3 := card_threeAPs_le B
  have h4 := card_fourAPs_le B
  omega

theorem kappaAP_succ_sub (k : Nat) (hk : 1 ≤ k) :
    kappaAP (k + 1) - kappaAP k =
      ((k - 1 : Nat) : Int) - ((k / 2 : Nat) : Int) - ((k / 3 : Nat) : Int) := by
  unfold kappaAP
  have hch := choose2_succ k
  have h3 : count3AP (k + 1) = count3AP k + k / 2 := rfl
  have h4 : count4AP (k + 1) = count4AP k + k / 3 := rfl
  rw [hch, h3, h4]
  omega

theorem kappaAP_mono_ge_six (k m : Nat) (hk : 6 ≤ k) (hkm : k ≤ m) :
    kappaAP k ≤ kappaAP m := by
  induction m with
  | zero => omega
  | succ t ih =>
    by_cases hkt : k ≤ t
    · have hih := ih hkt
      have hstep := kappaAP_succ_sub t (by omega)
      omega
    · have hkeq : k = t + 1 := by omega
      subst hkeq
      exact Int.le_refl _

theorem isKAP_card (P : Finset Int) (k : Nat) (hP : isKAP P k) : P.card = k := by
  rcases hP with ⟨a, d, hd, rfl⟩
  have hinj : Function.Injective (fun i : Nat => a + (i : Int) * d) := by
    intro i j hij
    dsimp only at hij
    have hmul : ((i : Int) - (j : Int)) * d = 0 := by
      rw [Int.sub_mul]
      omega
    rcases Int.mul_eq_zero.mp hmul with h | h
    · omega
    · omega
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- **Theorem 4 (Real Lemma M Superset Lower Bound on `Finset Int`)**:
    If `P subset B`, `P` is a `k`-AP, and `k >= 6`, then `kappaAP k <= kappa B`. -/
theorem lemma_M_superset_kAP (P B : Finset Int) (k : Nat)
    (hsub : P ⊆ B) (hP : isKAP P k) (hk : 6 ≤ k) :
    kappaAP k ≤ kappa B := by
  have hcardP : P.card = k := isKAP_card P k hP
  have hkm : k ≤ B.card := by
    rw [← hcardP]
    exact Finset.card_le_card hsub
  have hmono : kappaAP k ≤ kappaAP B.card := kappaAP_mono_ge_six k B.card hk hkm
  have hX : kappaAP B.card ≤ kappa B := lemma_X_kappa_ge_kappaAP B
  omega

#print axioms Erdos272FinsetInt.card_threeAPs_le
#print axioms Erdos272FinsetInt.card_fourAPs_le
#print axioms Erdos272FinsetInt.lemma_X_kappa_ge_kappaAP
#print axioms Erdos272FinsetInt.lemma_M_superset_kAP

end Erdos272FinsetInt
