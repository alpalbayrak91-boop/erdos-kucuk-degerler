/-
Copyright 2026 Alp Albayrak (AlpLab).
Licensed under the Apache License, Version 2.0.

Unconditional Lean 4 + Mathlib4 proof of Browkin-Schinzel (1995):
  FormalConjectures/ErdosProblems/418.lean ::
    Erdos418.erdos_418.variants.soln
    Erdos418.erdos_418

Zero `sorry`, zero `native_decide` (zero `Lean.ofReduceBool`),
default `maxRecDepth`, using only `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Erdos418

/-! ### Part 1: Primality of 509203 and 127301 and the Riesel Covering System -/

private lemma prime_509203 : Nat.Prime 509203 := by norm_num

private lemma prime_127301 : Nat.Prime 127301 := by norm_num

/-- Every integer `2 ^ m * 509203 - 1` (`m ≥ 1`) is divisible by one of `{3, 5, 7, 13, 17, 241}`.
Since `2 ^ m * 509203 - 1 ≥ 1018405 > 241`, it is never prime. -/
private lemma riesel_509203_not_prime {m : ℕ} (hm : 1 ≤ m) :
    ¬ Nat.Prime (2 ^ m * 509203 - 1) := by
  have hge : 1018405 ≤ 2 ^ m * 509203 - 1 := by
    have h2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hmod_kill : ∀ q : ℕ, 1 < q → q < 1018405 → (2 ^ m * 509203) % q = 1 →
      ¬ Nat.Prime (2 ^ m * 509203 - 1) := by
    intro q hq1 hqlt hmod hp
    have hdiv := Nat.div_add_mod (2 ^ m * 509203) q
    rw [hmod] at hdiv
    have hdvd : q ∣ 2 ^ m * 509203 - 1 := ⟨(2 ^ m * 509203) / q, by omega⟩
    rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | hEq <;> omega
  have hpow_mod : ∀ (q d r : ℕ), 2 ^ d % q = 1 → m % d = r →
      (2 ^ m * 509203) % q = (2 ^ r * 509203) % q := by
    intro q d r h2d hmr
    have hsplit : m = d * (m / d) + r := by
      rw [← hmr]; exact (Nat.div_add_mod m d).symm
    rw [hsplit, pow_add, pow_mul, Nat.mul_mod, Nat.mul_mod ((2 ^ d) ^ (m / d)),
      Nat.pow_mod (2 ^ d), h2d, one_pow]
    simp
  by_cases h2 : m % 2 = 0
  · exact hmod_kill 3 (by norm_num) (by norm_num) (by rw [hpow_mod 3 2 0 (by norm_num) h2]; norm_num)
  by_cases h4 : m % 4 = 1
  · exact hmod_kill 5 (by norm_num) (by norm_num) (by rw [hpow_mod 5 4 1 (by norm_num) h4]; norm_num)
  by_cases h3 : m % 3 = 2
  · exact hmod_kill 7 (by norm_num) (by norm_num) (by rw [hpow_mod 7 3 2 (by norm_num) h3]; norm_num)
  by_cases h8 : m % 8 = 7
  · exact hmod_kill 17 (by norm_num) (by norm_num) (by rw [hpow_mod 17 8 7 (by norm_num) h8]; norm_num)
  by_cases h12 : m % 12 = 7
  · exact hmod_kill 13 (by norm_num) (by norm_num) (by rw [hpow_mod 13 12 7 (by norm_num) h12]; norm_num)
  have h24 : m % 24 = 3 := by omega
  exact hmod_kill 241 (by norm_num) (by norm_num) (by rw [hpow_mod 241 24 3 (by norm_num) h24]; norm_num)

/-! ### Part 2: Finite Kernel-Verified Branch-and-Bound for `ω(u) ≥ 3` (Default `maxRecDepth`) -/

private def oddPrimesLe577 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
   241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
   337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
   521, 523, 541, 547, 557, 563, 569, 571, 577]

private def smallPrimes23 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def memNat2 (x : ℕ) : List ℕ → Bool
  | [] => false
  | [a] => Nat.beq x a
  | a :: b :: rest => Nat.beq x a || Nat.beq x b || memNat2 x rest

private lemma mem_of_memNat2 : ∀ {x : ℕ} {L : List ℕ}, memNat2 x L = true → x ∈ L
  | _, [], h => by simp [memNat2] at h
  | x, [a], h => by
    simp only [memNat2, Nat.beq_eq] at h
    simp [h]
  | x, a :: b :: rest, h => by
    simp only [memNat2, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with (rfl | rfl) | hr
    · simp
    · simp
    · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (mem_of_memNat2 hr))

private def passesTrial23 (p : ℕ) : Bool :=
  Nat.ble 3 p && Nat.beq (p % 2) 1 &&
    (memNat2 p smallPrimes23 || smallPrimes23.all (fun d => !Nat.beq (p % d) 0))

private def checkRange2 : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, k =>
    (!passesTrial23 k || memNat2 k oddPrimesLe577) &&
    (!passesTrial23 (k + 1) || memNat2 (k + 1) oddPrimesLe577) &&
    checkRange2 n (k + 2)

private lemma checkRange2_sound : ∀ (n k p : ℕ),
    checkRange2 n k = true → k ≤ p → p < k + 2 * n →
    passesTrial23 p = true → memNat2 p oddPrimesLe577 = true
  | 0, _, _, _, h1, h2, _ => by omega
  | n + 1, k, p, hchk, h1, h2, hpass => by
    simp only [checkRange2, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk
    by_cases hp0 : p = k
    · subst hp0
      rcases hchk.1.1 with hno | hyes
      · rw [hpass] at hno; cases hno
      · exact hyes
    · by_cases hp1 : p = k + 1
      · subst hp1
        rcases hchk.1.2 with hno | hyes
        · rw [hpass] at hno; cases hno
        · exact hyes
      · exact checkRange2_sound n (k + 2) p hchk.2 (by omega) (by omega) hpass

private lemma cr_0 : checkRange2 50 0 = true := rfl
private lemma cr_1 : checkRange2 50 100 = true := rfl
private lemma cr_2 : checkRange2 50 200 = true := rfl
private lemma cr_3 : checkRange2 50 300 = true := rfl
private lemma cr_4 : checkRange2 50 400 = true := rfl
private lemma cr_5 : checkRange2 42 500 = true := rfl

private def isSortedLt : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isSortedLt (b :: rest)

private lemma isSortedLt_oddPrimesLe577 : isSortedLt oddPrimesLe577 = true := rfl

private lemma pairwise_lt_of_isSortedLt : ∀ {L : List ℕ}, isSortedLt L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isSortedLt, Bool.and_eq_true, Nat.blt_eq] at h
    have htail := pairwise_lt_of_isSortedLt h.2
    refine List.pairwise_cons.mpr ⟨?_, htail⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hrest
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp htail).1 y hrest)

private lemma oddPrimesLe577_pairwise_lt : oddPrimesLe577.Pairwise (· < ·) :=
  pairwise_lt_of_isSortedLt isSortedLt_oddPrimesLe577

private lemma mem_oddPrimesLe577_of_prime {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hle : p ≤ 582) : p ∈ oddPrimesLe577 := by
  have hpass : passesTrial23 p = true := by
    simp only [passesTrial23, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Bool.or_eq_true,
      List.all_eq_true, Bool.not_eq_true']
    refine ⟨⟨by have := hp.two_le; omega, hodd⟩, ?_⟩
    by_cases hsm : memNat2 p smallPrimes23 = true
    · exact Or.inl hsm
    · right
      intro d hd
      have hne : p ≠ d := by
        intro heq; subst heq
        have hmem_bool : memNat2 p smallPrimes23 = true := by
          simp only [smallPrimes23, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        exact hsm hmem_bool
      have hdgt : 1 < d := by
        simp only [smallPrimes23, List.mem_cons, List.not_mem_nil, or_false] at hd
        omega
      cases hbeq : Nat.beq (p % d) 0
      · rfl
      · exfalso
        have hmod0 : p % d = 0 := Nat.beq_eq.mp hbeq
        have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod0
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
        · omega
        · exact hne hself.symm
  have hmem2 : memNat2 p oddPrimesLe577 = true := by
    by_cases h1 : p < 100
    · exact checkRange2_sound 50 0 p cr_0 (by omega) (by omega) hpass
    by_cases h2 : p < 200
    · exact checkRange2_sound 50 100 p cr_1 (by omega) (by omega) hpass
    by_cases h3 : p < 300
    · exact checkRange2_sound 50 200 p cr_2 (by omega) (by omega) hpass
    by_cases h4 : p < 400
    · exact checkRange2_sound 50 300 p cr_3 (by omega) (by omega) hpass
    by_cases h5 : p < 500
    · exact checkRange2_sound 50 400 p cr_4 (by omega) (by omega) hpass
    exact checkRange2_sound 42 500 p cr_5 (by omega) (by omega) hpass
  exact mem_of_memNat2 hmem2

private lemma sublist_of_pairwise_lt {L M : List ℕ}
    (hL : L.Pairwise (· < ·)) (hM : M.Pairwise (· < ·)) (hsub : ∀ x ∈ L, x ∈ M) :
    L.Sublist M := by
  induction M generalizing L with
  | nil =>
    cases L with
    | nil => exact List.Sublist.slnil
    | cons a t => exact absurd (hsub a (by simp)) (by simp)
  | cons m ms ih =>
    have hM' : ms.Pairwise (· < ·) := (List.pairwise_cons.mp hM).2
    have hm_lt : ∀ y ∈ ms, m < y := (List.pairwise_cons.mp hM).1
    cases L with
    | nil => exact List.nil_sublist _
    | cons a as =>
      have hL' : as.Pairwise (· < ·) := (List.pairwise_cons.mp hL).2
      have ha_lt : ∀ y ∈ as, a < y := (List.pairwise_cons.mp hL).1
      rcases List.mem_cons.mp (hsub a (by simp)) with ham | hams
      · subst ham
        apply List.Sublist.cons_cons
        apply ih hL' hM'
        intro y hy
        rcases List.mem_cons.mp (hsub y (by simp [hy])) with hym | hyms
        · subst hym; exact absurd (ha_lt y hy) (lt_irrefl _)
        · exact hyms
      · apply List.Sublist.cons
        apply ih hL hM'
        intro y hy
        rcases List.mem_cons.mp (hsub y hy) with hym | hyms
        · subst hym
          rcases List.mem_cons.mp hy with hya | hyas
          · subst hya; exact absurd (hm_lt y hams) (lt_irrefl _)
          · have h1 : y < a := hm_lt a hams
            have h2 : a < y := ha_lt y hyas
            omega
        · exact hyms

private def checkLeaf (w phi cnt : ℕ) : Bool :=
  if Nat.ble 2 cnt then
    (!Nat.beq ((1018406 - phi) % (2 * w - phi)) 0) || Nat.beq w 65 || Nat.beq w 85
  else true

private lemma checkLeaf_sound {w phi cnt : ℕ} (hchk : checkLeaf w phi cnt = true) (h2 : 2 ≤ cnt) :
    ((1018406 - phi) % (2 * w - phi) ≠ 0) ∨ w = 65 ∨ w = 85 := by
  have hble : Nat.ble 2 cnt = true := Nat.ble_eq.mpr h2
  simp only [checkLeaf, hble, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at hchk
  rcases hchk with (h1 | h2) | h3
  · left; intro h0; rw [Nat.beq_eq.mpr h0] at h1; cases h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

/-- Pure kernel branch-and-bound checker over `oddPrimesLe577` (2-unrolled, default `maxRecDepth`).
Evaluates in ~5s with zero axioms and zero `native_decide`. -/
private def checkSubcaseC2 : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], w, phi, cnt => checkLeaf w phi cnt
  | [p], w, phi, cnt =>
    if Nat.blt (w * p * p) 1018406 then
      checkLeaf w phi cnt && checkLeaf (w * p) (phi * (p - 1)) (cnt + 1)
    else checkLeaf w phi cnt
  | p1 :: p2 :: ps, w, phi, cnt =>
    if Nat.blt (w * p1 * p1) 1018406 then
      let r1 := checkSubcaseC2 (p2 :: ps) (w * p1) (phi * (p1 - 1)) (cnt + 1)
      if Nat.blt (w * p2 * p2) 1018406 then
        r1 && checkSubcaseC2 ps (w * p2) (phi * (p2 - 1)) (cnt + 1) && checkSubcaseC2 ps w phi cnt
      else r1 && checkLeaf w phi cnt
    else checkLeaf w phi cnt

private lemma checkSubcaseC2_true : checkSubcaseC2 oddPrimesLe577 1 1 0 = true := rfl

private lemma checkSubcaseC2_cons_cons (p1 p2 : ℕ) (ps : List ℕ) (w phi cnt : ℕ) :
    checkSubcaseC2 (p1 :: p2 :: ps) w phi cnt =
      if Nat.blt (w * p1 * p1) 1018406 then
        let r1 := checkSubcaseC2 (p2 :: ps) (w * p1) (phi * (p1 - 1)) (cnt + 1)
        if Nat.blt (w * p2 * p2) 1018406 then
          r1 && checkSubcaseC2 ps (w * p2) (phi * (p2 - 1)) (cnt + 1) && checkSubcaseC2 ps w phi cnt
        else r1 && checkLeaf w phi cnt
      else checkLeaf w phi cnt := rfl

private lemma list_prod_ge_one {L : List ℕ} (h : ∀ x ∈ L, 1 ≤ x) : 1 ≤ L.prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    nlinarith only [ha, ht]

private lemma empty_of_not_blt {p : ℕ} {ps L : List ℕ} {w : ℕ}
    (hps : (p :: ps).Pairwise (· < ·)) (hsub : L.Sublist (p :: ps))
    (hpos : ∀ x ∈ L, 1 ≤ x) (hbd : ∀ x ∈ L, (w * L.prod) * x < 1018406)
    (hnot : ¬ (w * p * p < 1018406)) : L = [] := by
  cases L with
  | nil => rfl
  | cons a L' =>
    exfalso
    have hp_lt : ∀ y ∈ ps, p < y := (List.pairwise_cons.mp hps).1
    have ha_mem : a ∈ p :: ps := hsub.subset (by simp)
    have hp_le_a : p ≤ a := by
      rcases List.mem_cons.mp ha_mem with rfl | haps
      · exact le_refl _
      · exact le_of_lt (hp_lt a haps)
    have hL'_ge1 : 1 ≤ L'.prod := list_prod_ge_one (fun x hx => hpos x (by simp [hx]))
    have ha_bd : (w * (a * L'.prod)) * a < 1018406 := by
      simpa [List.prod_cons] using hbd a (by simp)
    have hle1 : w * a ≤ w * (a * L'.prod) := by
      rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hle2 : w * p * p ≤ w * a * a :=
      Nat.mul_le_mul (Nat.mul_le_mul_left w hp_le_a) hp_le_a
    have hle3 : w * a * a ≤ w * (a * L'.prod) * a := Nat.mul_le_mul_right a hle1
    omega

private lemma checkSubcaseC2_sound : ∀ (n : ℕ) (ps L : List ℕ) (w phi cnt : ℕ),
    ps.length ≤ n →
    checkSubcaseC2 ps w phi cnt = true →
    ps.Pairwise (· < ·) →
    L.Sublist ps →
    L.Pairwise (· < ·) →
    (∀ x ∈ L, 1 ≤ x) →
    (∀ x ∈ L, (w * L.prod) * x < 1018406) →
    2 ≤ cnt + L.length →
    ((1018406 - phi * (L.map (· - 1)).prod) %
        (2 * (w * L.prod) - phi * (L.map (· - 1)).prod) ≠ 0) ∨
      w * L.prod = 65 ∨ w * L.prod = 85 := by
  intro n
  induction n with
  | zero =>
    intro ps L w phi cnt hlen_ps hchk _ hsub _ _ _ hlen
    have hps_nil : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hps_nil
    have hL : L = [] := List.sublist_nil.mp hsub
    subst hL
    simp only [List.length_nil, add_zero] at hlen
    simp only [List.prod_nil, List.map_nil, mul_one]
    exact checkLeaf_sound hchk hlen
  | succ n ih =>
    intro ps L w phi cnt hlen_ps hchk hps hsub hpair hpos hbd hlen
    match ps with
    | [] =>
      have hL : L = [] := List.sublist_nil.mp hsub
      subst hL
      simp only [List.length_nil, add_zero] at hlen
      simp only [List.prod_nil, List.map_nil, mul_one]
      exact checkLeaf_sound hchk hlen
    | [p] =>
      by_cases hwpp : w * p * p < 1018406
      · have hblt : Nat.blt (w * p * p) 1018406 = true := Nat.blt_eq.mpr hwpp
        simp only [checkSubcaseC2, hblt, ↓reduceIte, Bool.and_eq_true] at hchk
        cases hsub with
        | cons _ hsub' =>
          have hL : L = [] := List.sublist_nil.mp hsub'
          subst hL
          simp only [List.length_nil, add_zero] at hlen
          simp only [List.prod_nil, List.map_nil, mul_one]
          exact checkLeaf_sound hchk.1 hlen
        | cons_cons _ hsub' =>
          rename_i L'
          have hL' : L' = [] := List.sublist_nil.mp hsub'
          subst hL'
          simp only [List.length_cons, List.length_nil] at hlen
          simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil]
          exact checkLeaf_sound hchk.2 (by omega)
      · have hL : L = [] := empty_of_not_blt hps hsub hpos hbd hwpp
        subst hL
        have hblt : Nat.blt (w * p * p) 1018406 = false := by
          cases hb : Nat.blt (w * p * p) 1018406
          · rfl
          · exact absurd (Nat.blt_eq.mp hb) hwpp
        simp only [checkSubcaseC2, hblt, Bool.false_eq_true, ↓reduceIte] at hchk
        simp only [List.length_nil, add_zero] at hlen
        simp only [List.prod_nil, List.map_nil, mul_one]
        exact checkLeaf_sound hchk hlen
    | p1 :: p2 :: ps' =>
      have hps2 : (p2 :: ps').Pairwise (· < ·) := (List.pairwise_cons.mp hps).2
      have hps' : ps'.Pairwise (· < ·) := (List.pairwise_cons.mp hps2).2
      by_cases hw1 : w * p1 * p1 < 1018406
      · have hblt1 : Nat.blt (w * p1 * p1) 1018406 = true := Nat.blt_eq.mpr hw1
        rw [checkSubcaseC2_cons_cons] at hchk
        simp only [hblt1, ↓reduceIte] at hchk
        cases hsub with
        | cons_cons _ hsub1 =>
          rename_i L'
          have hr1 : checkSubcaseC2 (p2 :: ps') (w * p1) (phi * (p1 - 1)) (cnt + 1) = true := by
            cases hb2 : Nat.blt (w * p2 * p2) 1018406
            · simp only [hb2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
              exact hchk.1
            · simp only [hb2, ↓reduceIte, Bool.and_eq_true] at hchk
              exact hchk.1.1
          have hL'_pos : ∀ x ∈ L', 1 ≤ x := fun x hx => hpos x (by simp [hx])
          have hpair' : L'.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
          have hbd' : ∀ x ∈ L', ((w * p1) * L'.prod) * x < 1018406 := by
            intro x hx; simpa [List.prod_cons, mul_assoc] using hbd x (by simp [hx])
          have hlen' : 2 ≤ (cnt + 1) + L'.length := by simp only [List.length_cons] at hlen; omega
          have hres := ih (p2 :: ps') L' (w * p1) (phi * (p1 - 1)) (cnt + 1)
            (by simp only [List.length_cons] at hlen_ps ⊢; omega) hr1 hps2 hsub1 hpair' hL'_pos hbd' hlen'
          simpa [List.prod_cons, List.map_cons, mul_assoc] using hres
        | cons _ hsub_skip1 =>
          by_cases hw2 : w * p2 * p2 < 1018406
          · have hblt2 : Nat.blt (w * p2 * p2) 1018406 = true := Nat.blt_eq.mpr hw2
            simp only [hblt2, ↓reduceIte, Bool.and_eq_true] at hchk
            cases hsub_skip1 with
            | cons_cons _ hsub2 =>
              rename_i L'
              have hL'_pos : ∀ x ∈ L', 1 ≤ x := fun x hx => hpos x (by simp [hx])
              have hpair' : L'.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
              have hbd' : ∀ x ∈ L', ((w * p2) * L'.prod) * x < 1018406 := by
                intro x hx; simpa [List.prod_cons, mul_assoc] using hbd x (by simp [hx])
              have hlen' : 2 ≤ (cnt + 1) + L'.length := by simp only [List.length_cons] at hlen; omega
              have hres := ih ps' L' (w * p2) (phi * (p2 - 1)) (cnt + 1)
                (by simp only [List.length_cons] at hlen_ps; omega) hchk.1.2 hps' hsub2 hpair' hL'_pos hbd' hlen'
              simpa [List.prod_cons, List.map_cons, mul_assoc] using hres
            | cons _ hsub_skip2 =>
              exact ih ps' L w phi cnt
                (by simp only [List.length_cons] at hlen_ps; omega) hchk.2 hps' hsub_skip2 hpair hpos hbd hlen
          · have hL : L = [] := empty_of_not_blt hps2 hsub_skip1 hpos hbd hw2
            subst hL
            have hblt2 : Nat.blt (w * p2 * p2) 1018406 = false := by
              cases hb : Nat.blt (w * p2 * p2) 1018406
              · rfl
              · exact absurd (Nat.blt_eq.mp hb) hw2
            simp only [hblt2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
            simp only [List.length_nil, add_zero] at hlen
            simp only [List.prod_nil, List.map_nil, mul_one]
            exact checkLeaf_sound hchk.2 hlen
      · have hL : L = [] := empty_of_not_blt hps hsub hpos hbd hw1
        subst hL
        have hblt1 : Nat.blt (w * p1 * p1) 1018406 = false := by
          cases hb : Nat.blt (w * p1 * p1) 1018406
          · rfl
          · exact absurd (Nat.blt_eq.mp hb) hw1
        rw [checkSubcaseC2_cons_cons] at hchk
        simp only [hblt1, Bool.false_eq_true, ↓reduceIte] at hchk
        simp only [List.length_nil, add_zero] at hlen
        simp only [List.prod_nil, List.map_nil, mul_one]
        exact checkLeaf_sound hchk hlen

/-! ### Part 3: Totient and Squarefree Lemmas -/

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps, Finset.prod_insert hps]
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
      rcases hdvd with ⟨q, hqs, hpq⟩
      have hqp : q.Prime := hs q hqs
      rcases hqp.eq_one_or_self_of_dvd p hpq with h1 | rfl
      · exact hp.ne_one h1
      · exact hps hqs
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, ih hs]

private lemma four_dvd_totient_of_two_odd_primeFactors {u : ℕ} (hodd : u % 2 = 1)
    (h2 : 2 ≤ u.primeFactors.card) : 4 ∣ u.totient := by
  have hu0 : u ≠ 0 := by omega
  rcases Finset.one_lt_card.mp (by omega : 1 < u.primeFactors.card) with ⟨p₁, hp₁m, p₂, hp₂m, hne⟩
  have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁m
  have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂m
  have hp₁_dvd : p₁ ∣ u := Nat.dvd_of_mem_primeFactors hp₁m
  have hp₂_dvd : p₂ ∣ u := Nat.dvd_of_mem_primeFactors hp₂m
  have hp₁_odd : p₁ ≠ 2 := by intro h; subst h; omega
  have hp₂_odd : p₂ ≠ 2 := by intro h; subst h; omega
  have hp₁_ge3 : 3 ≤ p₁ := by have := hp₁.two_le; omega
  have hp₂_ge3 : 3 ≤ p₂ := by have := hp₂.two_le; omega
  set proj := p₁ ^ u.factorization p₁
  set compl := u / p₁ ^ u.factorization p₁
  have hsplit : proj * compl = u := Nat.ordProj_mul_ordCompl_eq_self u p₁
  have hcop : Nat.Coprime proj compl := (Nat.coprime_ordCompl hp₁ hu0).pow_left _
  have htot : u.totient = proj.totient * compl.totient := by
    conv_lhs => rw [← hsplit]
    exact Nat.totient_mul hcop
  have he1 : 1 ≤ u.factorization p₁ := by
    have := Nat.Prime.factorization_pos_of_dvd hp₁ hu0 hp₁_dvd
    omega
  have hproj_ge3 : 3 ≤ proj := by
    calc 3 ≤ p₁ := hp₁_ge3
      _ = p₁ ^ 1 := (pow_one p₁).symm
      _ ≤ p₁ ^ (u.factorization p₁) := Nat.pow_le_pow_right hp₁.pos he1
  have hcompl_dvd : p₂ ∣ compl := by
    have hcop2 : Nat.Coprime p₂ proj := by
      exact (hp₂.coprime_iff_not_dvd.mpr fun h => by
        have := hp₂.dvd_of_dvd_pow h
        rcases hp₁.eq_one_or_self_of_dvd p₂ this with h1 | hEq
        · exact hp₂.ne_one h1
        · exact hne hEq.symm)
    exact hcop2.dvd_of_dvd_mul_left (by rw [hsplit]; exact hp₂_dvd)
  have hcompl_pos : 0 < compl := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hsplit; exact hu0 hsplit.symm)
  have hcompl_ge3 : 3 ≤ compl := le_trans hp₂_ge3 (Nat.le_of_dvd hcompl_pos hcompl_dvd)
  have heven1 : Even proj.totient := Nat.totient_even hproj_ge3
  have heven2 : Even compl.totient := Nat.totient_even hcompl_ge3
  rcases heven1 with ⟨k₁, hk₁⟩
  rcases heven2 with ⟨k₂, hk₂⟩
  rw [htot, hk₁, hk₂]
  exact ⟨k₁ * k₂, by ring⟩

private lemma squarefree_of_two_mul_sub_totient_eq {u : ℕ} (hodd : u % 2 = 1)
    (heq : 2 * u - u.totient = 1018406) : Squarefree u := by
  have hu0 : u ≠ 0 := by omega
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp_dvd_u : p ∣ u := dvd_of_mul_left_dvd hpp
  have hp_odd : p ≠ 2 := by intro h; subst h; omega
  set proj := p ^ u.factorization p
  set compl := u / p ^ u.factorization p
  have hsplit : proj * compl = u := Nat.ordProj_mul_ordCompl_eq_self u p
  have hcop : Nat.Coprime proj compl := (Nat.coprime_ordCompl hp hu0).pow_left _
  have htot : u.totient = proj.totient * compl.totient := by
    conv_lhs => rw [← hsplit]
    exact Nat.totient_mul hcop
  have he2 : 2 ≤ u.factorization p := by
    have hpow : p ^ 2 ∣ u := by simpa [sq] using hpp
    exact (hp.pow_dvd_iff_le_factorization hu0).mp hpow
  have hp_dvd_tot : p ∣ u.totient := by
    rw [htot, Nat.totient_prime_pow hp (by omega : 0 < u.factorization p)]
    have h1 : p ∣ p ^ (u.factorization p - 1) := dvd_pow_self p (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
  have hp_dvd_rhs : p ∣ 1018406 := by
    rw [← heq]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hp_dvd_u 2) hp_dvd_tot
  have hp_dvd_509203 : p ∣ 509203 := by
    have hcop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (by
      intro h; rcases Nat.prime_two.eq_one_or_self_of_dvd p h with h1 | h2
      · exact hp.ne_one h1
      · exact hp_odd h2)
    exact hcop2.dvd_of_dvd_mul_left (by simpa using hp_dvd_rhs)
  rcases prime_509203.eq_one_or_self_of_dvd p hp_dvd_509203 with h1 | hp509
  · exact hp.ne_one h1
  · have hle : p * p ≤ u := Nat.le_of_dvd (by omega) hpp
    have htot_le_u : u.totient ≤ u := Nat.totient_le u
    have hbig : 1018407 ≤ p * p := by rw [hp509]; norm_num
    clear * - hle htot_le_u hbig heq; omega

/-! ### Part 4: Eliminating `ω(u) ≥ 2` for `2 * u - φ(u) = 1018406` -/

private lemma no_odd_two_primeFactors {u : ℕ} (hodd : u % 2 = 1)
    (h2 : 2 ≤ u.primeFactors.card) (heq : 2 * u - u.totient = 1018406) : False := by
  have hu_sf : Squarefree u := squarefree_of_two_mul_sub_totient_eq hodd heq
  have hu_prod : ∏ p ∈ u.primeFactors, p = u := Nat.prod_primeFactors_of_squarefree hu_sf
  have hu_tot : u.totient = ∏ p ∈ u.primeFactors, (p - 1) := by
    conv_lhs => rw [← hu_prod]
    exact totient_prod_primes u.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hu_gt1 : 1 < u := by
    rcases Finset.card_pos.mp (by omega : 0 < u.primeFactors.card) with ⟨p, hp⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have := Nat.le_of_dvd (by omega) hd
    have := hpp.two_le
    omega
  have htot_lt : u.totient < u := Nat.totient_lt u hu_gt1
  have hu_lt : u < 1018406 := by omega
  by_cases hcard2 : u.primeFactors.card = 2
  · -- Subcase C1: u = p * q, (p + 1) * (q + 1) = 1018408 = 8 * 127301
    rcases Finset.card_eq_two.mp hcard2 with ⟨p, q, hpq, hpf⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
    have hq : q.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
    have hu_eq : u = p * q := by rw [← hu_prod, hpf, Finset.prod_pair hpq]
    have htot_eq : u.totient = (p - 1) * (q - 1) := by rw [hu_tot, hpf, Finset.prod_pair hpq]
    have hp_ge3 : 3 ≤ p := by
      have := hp.two_le
      have : p ≠ 2 := by intro h; subst h; rw [hu_eq] at hodd; omega
      omega
    have hq_ge3 : 3 ≤ q := by
      have := hq.two_le
      have : q ≠ 2 := by intro h; subst h; rw [hu_eq] at hodd; omega
      omega
    have hprod_eq : (p + 1) * (q + 1) = 8 * 127301 := by
      have h1 : 2 * (p * q) - (p - 1) * (q - 1) = 1018406 := by rw [← hu_eq, ← htot_eq]; exact heq
      have hsub : (p - 1) * (q - 1) ≤ 2 * (p * q) := by
        have : (p - 1) * (q - 1) ≤ p * q := Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1)
        omega
      have hp1 : 1 ≤ p := by omega
      have hq1 : 1 ≤ q := by omega
      zify [hp1, hq1, hsub] at h1 ⊢
      linarith
    have hkill : ∀ a b : ℕ, a.Prime → b.Prime → 3 ≤ a → a < b →
        (a + 1) * (b + 1) = 8 * 127301 → False := by
      intro a b ha hb ha3 hab hmul
      have hlt_sq : (a + 1) * (a + 1) < 8 * 127301 := by nlinarith only [hab, hmul]
      have hnotdvd : ¬ (127301 ∣ a + 1) := by
        intro hd
        have hle := Nat.le_of_dvd (by omega) hd
        nlinarith only [hlt_sq, hle]
      have hcop : Nat.Coprime (a + 1) 127301 :=
        (prime_127301.coprime_iff_not_dvd.mpr hnotdvd).symm
      have hdvd8 : a + 1 ∣ 8 := hcop.dvd_of_dvd_mul_right ⟨b + 1, hmul.symm⟩
      have ha1_le8 : a + 1 ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd8
      have hmod8 : 8 % (a + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd8
      have ha1_cases : a + 1 = 4 ∨ a + 1 = 8 := by
        have h5 : a + 1 = 4 ∨ a + 1 = 5 ∨ a + 1 = 6 ∨ a + 1 = 7 ∨ a + 1 = 8 := by omega
        rcases h5 with h | h | h | h | h
        · exact Or.inl h
        · rw [h] at hmod8; norm_num at hmod8
        · rw [h] at hmod8; norm_num at hmod8
        · rw [h] at hmod8; norm_num at hmod8
        · exact Or.inr h
      rcases ha1_cases with h4 | h8
      · rw [h4] at hmul
        have hb_val : b = 254601 := by omega
        rw [hb_val] at hb
        have hd3 : 3 ∣ 254601 := by norm_num
        rcases hb.eq_one_or_self_of_dvd 3 hd3 with h1 | h2 <;> omega
      · rw [h8] at hmul
        have hb_val : b = 127300 := by omega
        rw [hb_val] at hb
        have hd2 : 2 ∣ 127300 := by norm_num
        rcases hb.eq_one_or_self_of_dvd 2 hd2 with h1 | h2 <;> omega
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact hkill p q hp hq hp_ge3 hlt hprod_eq
    · exact hkill q p hq hp hq_ge3 hgt (by rw [mul_comm]; exact hprod_eq)
  · -- Subcase C2: u.primeFactors.card ≥ 3
    have hne : u.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    set q := u.primeFactors.max' hne
    have hq_mem : q ∈ u.primeFactors := Finset.max'_mem u.primeFactors hne
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    set S := u.primeFactors.erase q
    have hS_card : 2 ≤ S.card := by
      rw [Finset.card_erase_of_mem hq_mem]; omega
    have hS_sub : S ⊆ u.primeFactors := Finset.erase_subset q u.primeFactors
    have hS_primes : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS_sub hp)
    have hS_odd : ∀ p ∈ S, p % 2 = 1 := by
      intro p hp
      have hp_dvd : p ∣ u := Nat.dvd_of_mem_primeFactors (hS_sub hp)
      have hpp := hS_primes p hp
      have : p ≠ 2 := by intro h; subst h; omega
      have := hpp.two_le
      rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hd2 : 2 ∣ p := ⟨k, by omega⟩
        rcases hpp.eq_one_or_self_of_dvd 2 hd2 with h1 | h2 <;> omega
      · omega
    have hS_lt_q : ∀ p ∈ S, p < q := by
      intro p hp
      have hle : p ≤ q := Finset.le_max' u.primeFactors p (hS_sub hp)
      have hne_pq : p ≠ q := (Finset.mem_erase.mp hp).1
      omega
    set w := ∏ p ∈ S, p
    have hu_wq : u = w * q := by
      rw [← hu_prod, ← Finset.mul_prod_erase u.primeFactors (fun p => p) hq_mem, mul_comm]
    have hphi_w : w.totient = ∏ p ∈ S, (p - 1) := totient_prod_primes S hS_primes
    have hu_tot_wq : u.totient = w.totient * (q - 1) := by
      rw [hu_tot, hphi_w, ← Finset.mul_prod_erase u.primeFactors (fun p => p - 1) hq_mem, mul_comm]
    have hS_le_582 : ∀ p ∈ S, p ≤ 582 := by
      intro p hp
      by_cases hp3 : p ≤ 3
      · omega
      · rcases Finset.exists_mem_ne (by omega : 1 < S.card) p with ⟨p', hp'S, hp'ne⟩
        have hp'_ge3 : 3 ≤ p' := by
          have := (hS_primes p' hp'S).two_le
          have := hS_odd p' hp'S
          omega
        have hpp'_dvd : p * p' ∣ w := by
          have hpair : ({p, p'} : Finset ℕ) ⊆ S := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hsub_dvd := Finset.prod_dvd_prod_of_subset {p, p'} S id hpair
          simpa [Finset.prod_pair (Ne.symm hp'ne)] using hsub_dvd
        have hw_pos : 0 < w := Finset.prod_pos (fun x hx => (hS_primes x hx).pos)
        have hpp'_le : p * p' ≤ w := Nat.le_of_dvd hw_pos hpp'_dvd
        have h3p_le : 3 * p ≤ w := by nlinarith only [hp'_ge3, hpp'_le]
        have hpq : p < q := hS_lt_q p hp
        have h3pp : 3 * p * p < 1018406 := by nlinarith only [h3p_le, hpq, hu_wq, hu_lt]
        nlinarith only [h3pp]
    set L := S.sort (· ≤ ·)
    have hL_mem : ∀ x, x ∈ L ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
    have hL_nodup : L.Nodup := Finset.sort_nodup S (· ≤ ·)
    have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have hL_lt : L.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem] at hL_sorted ⊢
      intro i j hi hj hij
      have hle := hL_sorted i j hi hj hij
      have hne_ij : L[i] ≠ L[j] := by
        intro heq
        have hfin : (⟨i, hi⟩ : Fin L.length) = ⟨j, hj⟩ :=
          List.nodup_iff_injective_getElem.mp hL_nodup heq
        have := Fin.mk.inj hfin
        omega
      omega
    have hL_in_ops : ∀ x ∈ L, x ∈ oddPrimesLe577 := fun x hx =>
      mem_oddPrimesLe577_of_prime (hS_primes x ((hL_mem x).mp hx))
        (hS_odd x ((hL_mem x).mp hx)) (hS_le_582 x ((hL_mem x).mp hx))
    have hL_sub : L.Sublist oddPrimesLe577 :=
      sublist_of_pairwise_lt hL_lt oddPrimesLe577_pairwise_lt hL_in_ops
    have hL_perm : L.Perm S.toList := Finset.sort_perm_toList S (· ≤ ·)
    have hL_prod : L.prod = w := by
      rw [hL_perm.prod_eq, ← Multiset.prod_coe, Finset.coe_toList, ← Multiset.map_id S.val]; rfl
    have hL_phi : (L.map (· - 1)).prod = w.totient := by
      rw [hphi_w, (hL_perm.map (· - 1)).prod_eq, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    have hL_pos : ∀ x ∈ L, 1 ≤ x := fun x hx => (hS_primes x ((hL_mem x).mp hx)).pos
    have hL_bd : ∀ x ∈ L, (1 * L.prod) * x < 1018406 := by
      intro x hx
      rw [one_mul, hL_prod]
      have hxq : x < q := hS_lt_q x ((hL_mem x).mp hx)
      have hw_pos : 0 < w := Finset.prod_pos (fun y hy => (hS_primes y hy).pos)
      nlinarith only [hxq, hw_pos, hu_wq, hu_lt]
    have hL_len : 2 ≤ 0 + L.length := by
      rw [zero_add, Finset.length_sort]; exact hS_card
    have hchk := checkSubcaseC2_sound oddPrimesLe577.length oddPrimesLe577 L 1 1 0
      (le_refl _) checkSubcaseC2_true oddPrimesLe577_pairwise_lt hL_sub hL_lt hL_pos hL_bd hL_len
    simp only [one_mul, hL_prod, hL_phi] at hchk
    have hwtot_le : w.totient ≤ w := Nat.totient_le w
    have hw_pos : 0 < w := Finset.prod_pos (fun y hy => (hS_primes y hy).pos)
    have hq_pos : 1 ≤ q := hq_prime.pos
    have hdiv_eq : q * (2 * w - w.totient) = 1018406 - w.totient := by
      have h1 : 2 * (w * q) - w.totient * (q - 1) = 1018406 := by
        rw [← hu_wq, ← hu_tot_wq]; exact heq
      have hsub1 : w.totient * (q - 1) ≤ 2 * (w * q) := by
        have : w.totient * (q - 1) ≤ w * q := Nat.mul_le_mul hwtot_le (Nat.sub_le q 1)
        omega
      have hsub2 : w.totient ≤ 1018406 := by
        have : w ≤ w * q := Nat.le_mul_of_pos_right w hq_pos
        omega
      have hwtot_le2 : w.totient ≤ 2 * w := by omega
      zify [hwtot_le2, hq_pos, hsub1, hsub2] at h1 ⊢
      linarith
    have hmod0 : (1018406 - w.totient) % (2 * w - w.totient) = 0 := by
      rw [← hdiv_eq, mul_comm]; exact Nat.mul_mod_right _ _
    rcases hchk with hne0 | hw65 | hw85
    · exact hne0 hmod0
    · have hwtot65 : w.totient = 48 := by
        rw [hw65, show (65 : ℕ) = 5 * 13 by norm_num, Nat.totient_mul (by decide),
          Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
      rw [hwtot65, hw65] at hdiv_eq
      have hq_val : q = 12419 := by omega
      rw [hq_val] at hq_prime
      have hd11 : 11 ∣ 12419 := by norm_num
      rcases hq_prime.eq_one_or_self_of_dvd 11 hd11 with h1 | h2 <;> omega
    · have hwtot85 : w.totient = 64 := by
        rw [hw85, show (85 : ℕ) = 5 * 17 by norm_num, Nat.totient_mul (by decide),
          Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
      rw [hwtot85, hw85] at hdiv_eq
      have hq_val : q = 9607 := by omega
      rw [hq_val] at hq_prime
      have hd13 : 13 ∣ 9607 := by norm_num
      rcases hq_prime.eq_one_or_self_of_dvd 13 hd13 with h1 | h2 <;> omega

/-! ### Part 5: Main Theorems (`erdos_418.variants.soln` and `erdos_418`) -/

/-- Browkin-Schinzel (1995): Every integer of the form `2 ^ (k + 1) * 509203` is a non-cototient.
Matches `FormalConjectures/ErdosProblems/418.lean` verbatim with zero `native_decide`. -/
theorem erdos_418.variants.soln :
    { 2 ^ (k + 1) * 509203 | k } ⊆ { (n - n.totient : ℕ) | n }ᶜ := by
  rintro x ⟨k, rfl⟩ ⟨n, hn⟩
  have hrhs_ge : 1018406 ≤ 2 ^ (k + 1) * 509203 := by
    have h2 : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hn_ge3 : 3 ≤ n := by
    have := Nat.totient_le n; omega
  have htot_even : Even n.totient := Nat.totient_even hn_ge3
  have hrhs_even : Even (2 ^ (k + 1) * 509203) := by
    refine ⟨2 ^ k * 509203, ?_⟩; rw [pow_succ]; ring
  have hn_even : Even n := by
    have hle : n.totient ≤ n := Nat.totient_le n
    have hadd : n = (n - n.totient) + n.totient := (Nat.sub_add_cancel hle).symm
    rw [hadd, hn]
    exact hrhs_even.add htot_even
  have hn0 : n ≠ 0 := by omega
  set a := n.factorization 2
  set u := n / 2 ^ a
  have ha_ge1 : 1 ≤ a := by
    have hd2 : 2 ∣ n := even_iff_two_dvd.mp hn_even
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 hd2
  have hu_odd : u % 2 = 1 := by
    have hnd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two hn0
    omega
  have hsplit : 2 ^ a * u = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hcop : Nat.Coprime (2 ^ a) u := (Nat.coprime_ordCompl Nat.prime_two hn0).pow_left _
  have htot_n : n.totient = 2 ^ (a - 1) * u.totient := by
    rw [← hsplit, Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two ha_ge1]
    simp
  have hkey : 2 ^ (a - 1) * (2 * u - u.totient) = 2 ^ (k + 1) * 509203 := by
    have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
    rw [← hn, htot_n, ← hsplit, h2a, mul_assoc, ← Nat.mul_sub_left_distrib]
  have hu_ne1 : u ≠ 1 := by
    intro h1
    rw [h1] at hkey
    simp only [Nat.totient_one, mul_one] at hkey
    have h509_dvd : 509203 ∣ 2 ^ (a - 1) := ⟨2 ^ (k + 1), by linarith⟩
    have h509_dvd2 : 509203 ∣ 2 := prime_509203.dvd_of_dvd_pow h509_dvd
    have := Nat.le_of_dvd (by norm_num) h509_dvd2
    omega
  have hu_ge3 : 3 ≤ u := by
    have : ∀ x : ℕ, x % 2 = 1 → x ≠ 1 → 3 ≤ x := fun x h1 h2 => by omega
    exact this u hu_odd hu_ne1
  have hpf_pos : 1 ≤ u.primeFactors.card := by
    have hne : u.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    exact Finset.card_pos.mpr hne
  by_cases hpf1 : u.primeFactors.card = 1
  · -- u = p ^ e for a single odd prime p
    rcases Finset.card_eq_one.mp hpf1 with ⟨p, hpf_eq⟩
    have hp_mem : p ∈ u.primeFactors := by rw [hpf_eq]; simp
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_odd : p ≠ 2 := by
      intro h; subst h
      have := Nat.dvd_of_mem_primeFactors hp_mem; omega
    have hu_pow : u = p ^ (u.factorization p) := by
      have h1 := Nat.prod_factorization_pow_eq_self (show u ≠ 0 by omega)
      rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton] at h1
      exact h1.symm
    set e := u.factorization p
    have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
    have htot_u : u.totient = p ^ (e - 1) * (p - 1) := by
      rw [hu_pow]; exact Nat.totient_prime_pow hp he1
    have h2u_sub : 2 * u - u.totient = p ^ (e - 1) * (p + 1) := by
      have hpe : p ^ e = p ^ (e - 1) * p := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
      have hp1 : 1 ≤ p := hp.pos
      have hle : p ^ (e - 1) * (p - 1) ≤ 2 * (p ^ (e - 1) * p) := by
        have : p ^ (e - 1) * (p - 1) ≤ p ^ (e - 1) * p := Nat.mul_le_mul_left _ (Nat.sub_le p 1)
        omega
      rw [htot_u, hu_pow, hpe]
      zify [hp1, hle] at ⊢
      ring
    rw [h2u_sub] at hkey
    by_cases he_eq1 : e = 1
    · -- Subcase A: u = p (odd prime) -> p = 2^m * 509203 - 1, killed by Riesel covering
      rw [he_eq1] at hkey
      simp only [Nat.sub_self, pow_zero, one_mul] at hkey
      have hp1_even : 2 ∣ p + 1 := by
        have := hp.two_le
        rcases Nat.even_or_odd p with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hd2 : 2 ∣ p := ⟨t, by omega⟩
          rcases hp.eq_one_or_self_of_dvd 2 hd2 with h1 | h2 <;> omega
        · exact ⟨t + 1, by omega⟩
      rcases hp1_even with ⟨s, hs⟩
      have h2a_dvd : 2 ^ a ∣ 2 ^ (k + 1) * 509203 := by
        refine ⟨s, ?_⟩
        have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by
          conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
        rw [h2a, mul_assoc, ← hs, hkey]
      have hcop_2a : Nat.Coprime (2 ^ a) 509203 := Nat.Coprime.pow_left a (by decide)
      have h2a_dvd_2k : 2 ^ a ∣ 2 ^ (k + 1) := hcop_2a.dvd_of_dvd_mul_right h2a_dvd
      have ha_le : a ≤ k + 1 := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h2a_dvd_2k
      set m := k + 2 - a
      have hm1 : 1 ≤ m := by omega
      have hp1_eq : p + 1 = 2 ^ m * 509203 := by
        have hpow_split : 2 ^ (k + 1) = 2 ^ (a - 1) * 2 ^ m := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_split, mul_assoc] at hkey
        exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (a - 1)) hkey
      have hp_eq : p = 2 ^ m * 509203 - 1 := (Nat.eq_sub_of_add_eq hp1_eq)
      rw [hp_eq] at hp
      exact riesel_509203_not_prime hm1 hp
    · -- Subcase B: u = p ^ e with e ≥ 2 -> p = 509203, 127301 | 2^(k+1) impossible
      have he2 : 2 ≤ e := by omega
      have hpe_dvd : p ^ (e - 1) ∣ 2 ^ (k + 1) * 509203 := by
        refine ⟨2 ^ (a - 1) * (p + 1), ?_⟩; rw [← hkey]; ring
      have hcop_p2 : Nat.Coprime (p ^ (e - 1)) (2 ^ (k + 1)) := by
        apply Nat.Coprime.pow
        exact (hp.coprime_iff_not_dvd.mpr fun h => by
          rcases Nat.prime_two.eq_one_or_self_of_dvd p h with h1 | h2
          · exact hp.ne_one h1
          · exact hp_odd h2)
      have hpe_dvd_509 : p ^ (e - 1) ∣ 509203 := hcop_p2.dvd_of_dvd_mul_left hpe_dvd
      have hp_dvd_509 : p ∣ 509203 := dvd_trans (dvd_pow_self p (by omega)) hpe_dvd_509
      rcases prime_509203.eq_one_or_self_of_dvd p hp_dvd_509 with h1 | hp509
      · exact hp.ne_one h1
      · have he_eq2 : e = 2 := by
          by_contra hne2
          have he3 : 2 ≤ e - 1 := by omega
          have hle : p ^ (e - 1) ≤ 509203 := Nat.le_of_dvd (by norm_num) hpe_dvd_509
          have hsq : p ^ 2 ≤ p ^ (e - 1) := Nat.pow_le_pow_right hp.pos he3
          have hbig : 509204 ≤ p ^ 2 := by rw [hp509]; norm_num
          linarith only [hle, hsq, hbig]
        rw [he_eq2, hp509] at hkey
        simp only [Nat.reduceSub, pow_one] at hkey
        have hcancel : 2 ^ (a - 1) * 509204 = 2 ^ (k + 1) := by
          have : 509203 * (2 ^ (a - 1) * 509204) = 509203 * 2 ^ (k + 1) := by linarith only [hkey]
          exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
        have h127_dvd : 127301 ∣ 2 ^ (k + 1) := by
          refine ⟨2 ^ (a - 1) * 4, ?_⟩; linarith only [hcancel]
        have h127_dvd2 : 127301 ∣ 2 := prime_127301.dvd_of_dvd_pow h127_dvd
        have := Nat.le_of_dvd (by norm_num) h127_dvd2
        omega
  · -- Subcase C: u.primeFactors.card ≥ 2
    have hpf2 : 2 ≤ u.primeFactors.card := by omega
    have h4 : 4 ∣ u.totient := four_dvd_totient_of_two_odd_primeFactors hu_odd hpf2
    have htot_le : u.totient ≤ 2 * u := by have := Nat.totient_le u; omega
    have hmod4 : (2 * u - u.totient) % 4 = 2 := by
      rcases h4 with ⟨t, ht⟩; omega
    set t := (2 * u - u.totient) / 2
    have ht_eq : 2 * u - u.totient = 2 * t := by omega
    have ht_odd : t % 2 = 1 := by omega
    have hkey2 : 2 ^ a * t = 2 ^ (k + 1) * 509203 := by
      have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      rw [ht_eq] at hkey
      rw [h2a, mul_assoc]; exact hkey
    have hcop_t : Nat.Coprime t (2 ^ (k + 1)) := by
      exact Nat.Coprime.pow_right (k + 1) (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
    have ht_dvd_509 : t ∣ 509203 := hcop_t.dvd_of_dvd_mul_left ⟨2 ^ a, by rw [mul_comm t, hkey2]⟩
    have hcop_509 : Nat.Coprime 509203 (2 ^ a) := Nat.Coprime.pow_right a (by decide)
    have h509_dvd_t : 509203 ∣ t := hcop_509.dvd_of_dvd_mul_left ⟨2 ^ (k + 1), by rw [mul_comm 509203, ← hkey2]⟩
    have ht_eq_509 : t = 509203 := Nat.dvd_antisymm ht_dvd_509 h509_dvd_t
    have heq_u : 2 * u - u.totient = 1018406 := by rw [ht_eq, ht_eq_509]
    exact no_odd_two_primeFactors hu_odd hpf2 heq_u

/-- Corollary: There are infinitely many non-cototients (`Erdos418.erdos_418`). -/
theorem erdos_418 : { (n - n.totient : ℕ) | n }ᶜ.Infinite := by
  refine Set.Infinite.mono erdos_418.variants.soln ?_
  have hinj : Function.Injective (fun k : ℕ => 2 ^ (k + 1) * 509203) := by
    intro k₁ k₂ h
    have h2 : 2 ^ (k₁ + 1) = 2 ^ (k₂ + 1) := Nat.eq_of_mul_eq_mul_right (by norm_num) h
    have h3 := Nat.pow_right_injective (by norm_num : 2 ≤ 2) h2
    omega
  exact Set.infinite_range_of_injective hinj

end Erdos418

#print axioms Erdos418.erdos_418.variants.soln
#print axioms Erdos418.erdos_418
