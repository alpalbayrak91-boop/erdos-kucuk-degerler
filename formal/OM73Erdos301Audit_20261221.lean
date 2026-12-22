/-
  OM73Erdos301Audit_20261221.lean
  Pure-Init Lean 4 independent audit formalization for
  Open Math UltraMath session #73 (`chat-9a7698c0a9`, Erdos Problem 301).
  - 13 universal parametric theorems (zero sorry, zero native_decide, zero decide)
  - 3 finite witness/counterexample theorems explicitly marked `*_decide` (`0` axioms)
-/

namespace OM73Erdos301Audit

structure PosRat where
  num : Nat
  den : Nat
  den_pos : 0 < den

def PosRat.lt (x y : PosRat) : Prop :=
  x.num * y.den < y.num * x.den

def PosRat.eqv (x y : PosRat) : Prop :=
  x.num * y.den = y.num * x.den

def PosRat.add (x y : PosRat) : PosRat :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def unitFrac (d : Nat) (hd : 0 < d) : PosRat :=
  ⟨1, d, hd⟩

theorem arithmetic_lemma {N a b c : Nat} (hN : N < 2 * a) (hb : b ≤ N) (hc : c ≤ N)
    (hb0 : 0 < b) (hc0 : 0 < c) : b * c < a * (b + c) := by
  have hb2 : b < 2 * a := Nat.lt_of_le_of_lt hb hN
  have hc2 : c < 2 * a := Nat.lt_of_le_of_lt hc hN
  cases Nat.le_total b c with
  | inl hbc =>
    have h1 : b * c < b * (2 * a) := Nat.mul_lt_mul_of_pos_left hc2 hb0
    have h2 : b * (2 * a) = a * (b + b) := by
      rw [Nat.two_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]
    have h3 : a * (b + b) ≤ a * (b + c) := Nat.mul_le_mul_left a (Nat.add_le_add_left hbc b)
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3
  | inr hcb =>
    have h1 : c * b < c * (2 * a) := Nat.mul_lt_mul_of_pos_left hb2 hc0
    have h2 : c * (2 * a) = a * (c + c) := by
      rw [Nat.two_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm c a]
    have h3 : a * (c + c) ≤ a * (b + c) := Nat.mul_le_mul_left a (Nat.add_le_add_right hcb c)
    rw [Nat.mul_comm b c]
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3

theorem arithmetic_lemma_zero_counterexample :
    ∃ N a b c : Nat, N < 2 * a ∧ b ≤ N ∧ c ≤ N ∧ ¬ (b * c < a * (b + c)) :=
  ⟨1, 1, 0, 0, Nat.lt_succ_self 1, Nat.zero_le 1, Nat.zero_le 1, Nat.lt_irrefl 0⟩

theorem unitFrac_lt_add_of_top_half {N a b c : Nat}
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    (hN : N < 2 * a) (hb : b ≤ N) (hc : c ≤ N) :
    PosRat.lt (unitFrac a ha0) (PosRat.add (unitFrac b hb0) (unitFrac c hc0)) := by
  unfold PosRat.lt unitFrac PosRat.add
  simp only [Nat.one_mul]
  have hcore : b * c < a * (b + c) := arithmetic_lemma hN hb hc hb0 hc0
  have heq : (c + b) * a = a * (b + c) := by
    rw [Nat.add_comm c b, Nat.mul_comm (b + c) a]
  exact heq.symm ▸ hcore

theorem posRat_lt_add_right (x y z : PosRat) (hxy : PosRat.lt x y) :
    PosRat.lt x (PosRat.add y z) := by
  unfold PosRat.lt PosRat.add at *
  have hmul : (x.num * y.den) * z.den < (y.num * x.den) * z.den :=
    Nat.mul_lt_mul_of_pos_right hxy z.den_pos
  have hlhs : x.num * (y.den * z.den) = (x.num * y.den) * z.den :=
    (Nat.mul_assoc x.num y.den z.den).symm
  have hrhs1 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by
    rw [Nat.mul_assoc, Nat.mul_comm x.den z.den, ← Nat.mul_assoc]
  have hrhs2 : (y.num * z.den) * x.den ≤ (y.num * z.den + z.num * y.den) * x.den :=
    Nat.mul_le_mul_right x.den (Nat.le_add_right (y.num * z.den) (z.num * y.den))
  exact Nat.lt_of_lt_of_le (hlhs.symm ▸ hrhs1 ▸ hmul) hrhs2

def rsumTwoPlus (b c : Nat) (hb : 0 < b) (hc : 0 < c) : List {x : Nat // 0 < x} → PosRat
  | [] => PosRat.add (unitFrac b hb) (unitFrac c hc)
  | d :: ds => PosRat.add (rsumTwoPlus b c hb hc ds) (unitFrac d.1 d.2)

theorem top_half_no_unit_fraction_sum {N a b c : Nat}
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    (hN : N < 2 * a) (hb : b ≤ N) (hc : c ≤ N)
    (rest : List {x : Nat // 0 < x}) :
    ¬ PosRat.eqv (unitFrac a ha0) (rsumTwoPlus b c hb0 hc0 rest) := by
  have hlt : PosRat.lt (unitFrac a ha0) (rsumTwoPlus b c hb0 hc0 rest) := by
    induction rest with
    | nil => exact unitFrac_lt_add_of_top_half ha0 hb0 hc0 hN hb hc
    | cons d ds ih => exact posRat_lt_add_right _ _ _ ih
  intro heqv
  exact Nat.ne_of_lt hlt heqv

theorem top_half_card_pair (N : Nat) :
    (N - N / 2 = (N + 1) / 2) ∧ ((N + 1) - (N + 1) / 2 = (N + 2) / 2) := by
  induction N with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rcases ih with ⟨ih1, ih2⟩
    refine ⟨ih2, ?_⟩
    have hd1 : (n + 2) / 2 = n / 2 + 1 := Nat.add_div_right n (Nat.zero_lt_succ 1)
    have hd2 : (n + 3) / 2 = (n + 1) / 2 + 1 := Nat.add_div_right (n + 1) (Nat.zero_lt_succ 1)
    rw [hd1, hd2, Nat.succ_sub_succ_eq_sub (n + 1) (n / 2)]
    have hle : n / 2 ≤ n := Nat.div_le_self n 2
    rw [← ih1, Nat.succ_sub hle]

theorem top_half_card_identity (N : Nat) : N - N / 2 = (N + 1) / 2 :=
  (top_half_card_pair N).1

theorem padic_amp_le_half {N p k j : Nat} (hpk : p * k ≤ N) (hjk : 2 * j ≤ k) :
    2 * (j * p) ≤ N := by
  have h1 : (2 * j) * p ≤ k * p := Nat.mul_le_mul_right p hjk
  rw [Nat.mul_assoc 2 j p] at h1
  rw [Nat.mul_comm k p] at h1
  exact Nat.le_trans h1 hpk

theorem padic_amp_top_half_lower {N p k m : Nat} (hN : N < p * (k + 1)) (hm : k / 2 + 1 ≤ m) :
    N < 2 * (m * p) := by
  have hmod : k % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt k (Nat.zero_lt_succ 1))
  have hdiv : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
  have hk1 : k + 1 ≤ 2 * (k / 2 + 1) := by
    have hstep : 2 * (k / 2) + k % 2 + 1 ≤ 2 * (k / 2) + 1 + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_left hmod (2 * (k / 2))) 1
    rw [hdiv] at hstep
    have hrw : 2 * (k / 2 + 1) = 2 * (k / 2) + 1 + 1 := by
      rw [Nat.mul_add]
    exact hrw.symm ▸ hstep
  have hk2 : k + 1 ≤ 2 * m := Nat.le_trans hk1 (Nat.mul_le_mul_left 2 hm)
  have hpm : p * (k + 1) ≤ p * (2 * m) := Nat.mul_le_mul_left p hk2
  have hrw2 : p * (2 * m) = 2 * (m * p) := by
    rw [← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc, Nat.mul_comm p m]
  exact Nat.lt_of_lt_of_le hN (hrw2 ▸ hpm)

theorem padic_amp_upper_in_range {N p k m : Nat} (hpk : p * k ≤ N) (hmk : m ≤ k) :
    m * p ≤ N := by
  have h1 : m * p ≤ k * p := Nat.mul_le_mul_right p hmk
  rw [Nat.mul_comm k p] at h1
  exact Nat.le_trans h1 hpk

theorem padic_amp_square_gt_N {N p K : Nat} (hN : N < p * (K + 1)) (hp : K + 1 ≤ p) :
    N < p * p :=
  Nat.lt_of_lt_of_le hN (Nat.mul_le_mul_left p hp)

theorem padic_amp_disjoint_of_not_dvd {p q j1 j2 : Nat} (hnd : ¬ (p ∣ j2 * q)) :
    j1 * p ≠ j2 * q := by
  intro heq
  exact hnd ⟨j1, by rw [Nat.mul_comm p j1]; exact heq.symm⟩

theorem padic_amp_lifting_zero {u p : Nat} (hlt : u < p) (hdvd : p ∣ u) : u = 0 := by
  rcases hdvd with ⟨k, rfl⟩
  cases k with
  | zero => exact Nat.mul_zero p
  | succ k' =>
    have hge : p ≤ p * (k' + 1) := by
      have h1 : p * 1 ≤ p * (k' + 1) := Nat.mul_le_mul_left p (Nat.succ_le_succ (Nat.zero_le k'))
      rw [Nat.mul_one] at h1
      exact h1
    exact False.elim (Nat.lt_irrefl p (Nat.lt_of_le_of_lt hge hlt))

def HyperIndep {α : Type} (H : List (List α)) (S : α → Prop) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ¬ S x

theorem isolated_vertex_preserves_indep {α : Type} (H : List (List α)) (S : α → Prop) (v : α)
    (hiso : ∀ e ∈ H, v ∉ e) (hind : HyperIndep H S) :
    HyperIndep H (fun x => S x ∨ x = v) := by
  intro e he
  rcases hind e he with ⟨x, hxe, hns⟩
  refine ⟨x, hxe, ?_⟩
  intro hcomb
  cases hcomb with
  | inl hs => exact hns hs
  | inr hxv =>
    have hve : v ∈ e := hxv ▸ hxe
    exact hiso e he hve

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

def sumScaled (P : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (P / x) + sumScaled P xs

def natElem (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || natElem x ys

def allNoDup : List Nat → Bool
  | [] => true
  | x :: xs => !(natElem x xs) && allNoDup xs

def isUnitFracEq (a : Nat) (bs : List Nat) : Bool :=
  let all := a :: bs
  let P := listProd all
  (2 ≤ bs.length) && all.all (· > 0) && allNoDup all && (P / a == sumScaled P bs)

def isStrictSubset (xs ys : List Nat) : Bool :=
  xs.all (fun x => natElem x ys) && !(ys.all (fun y => natElem y xs))

theorem refute_m5_all_minimal_N6_decide :
    isUnitFracEq 2 [3, 6] = true ∧
    isUnitFracEq 1 [2, 3, 6] = true ∧
    isStrictSubset [2, 3, 6] [1, 2, 3, 6] = true := by decide

def m12Edges : List (List Nat) := [[2, 3, 6], [3, 4, 12], [4, 6, 12]]
def m12Divs : List Nat := [1, 2, 3, 4, 6, 12]
def hitsAll (S : List Nat) : Bool := m12Edges.all (fun e => e.any (fun x => natElem x S))
def doubleCoverY (v : Nat) : Nat := if v == 3 || v == 6 || v == 12 then 1 else 0

theorem m12_lp_integrality_gap_decide :
    (m12Divs.all (fun v => !hitsAll [v])) = true ∧
    hitsAll [6, 12] = true ∧
    (m12Edges.all (fun e => 2 ≤ (e.map doubleCoverY).foldl (· + ·) 0)) = true ∧
    (m12Divs.map doubleCoverY).foldl (· + ·) 0 = 3 := by decide

theorem divisor_box_and_m3_rational_identities_decide :
    (5179831 * 244608 < 192041 * 6604416) ∧
    (192041 * 943488 < 743221 * 244608) ∧
    (743221 * 77376 < 61487 * 943488) ∧
    (61487 * 2808 < 2233 * 77376) ∧
    (2233 * 19344 < 15437 * 2808) ∧
    (15437 * 9672 < 7759 * 19344) ∧
    (7759 * 1040 < 839 * 9672) ∧
    (839 * 5952 < 4865 * 1040) ∧
    (4865 * 806 < 667 * 5952) ∧
    (667 * 168 < 145 * 806) ∧
    (145 * 28 < 25 * 168) ∧
    ((667 * 1040 - 839 * 806) * 32240 = 671 * (806 * 1040)) ∧
    ((667 * 9672 - 7759 * 806) * 9672 = 245 * (806 * 9672)) ∧
    (3 * 240 - 1 * 4 = 179 * 4) := by decide

end OM73Erdos301Audit
