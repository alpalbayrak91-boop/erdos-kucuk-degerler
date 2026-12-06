/-!
# Babai-Sos Sidon Sets in Dihedral vs. Dicyclic Groups

## What this file proves
1. `dihedral_sidon1_imp_sidon2` (UNIVERSAL, all `n >= 1`, no `decide`): For EVERY integer `n >= 1`
   and EVERY subset `A ⊆ D_{2n}`, if `A` is a Babai-Sos Sidon set of the first kind
   (`x * y = z * w -> |{x, y, z, w}| <= 2`), then `A` is a Babai-Sos Sidon set of the second kind
   (`x * y⁻¹ = z * w⁻¹ -> |{x, y, z, w}| <= 2`).
2. `dihedral_sidon12_iff_sidon1` (UNIVERSAL, all `n >= 1`, no `decide`): In every `D_{2n}`,
   simultaneous (first + second kind) Sidon-ness is equivalent to first-kind Sidon-ness.
3. `d10_witness_is_sidon2` & `d10_witness_not_sidon1`: Explicit 4-element witness
   `A = {1, r, s, s r^2} ⊆ D_10` showing strict inclusion `S_1(D_10) ⊊ S_2(D_10)`.
4. `dic3_witness_is_sidon1` & `dic3_witness_not_sidon2`: Explicit 4-element witness
   `B = {1, r, r^4, s} ⊆ Dic_3` (order 12) showing `S_1(Dic_3) ⊈ S_2(Dic_3)`.

## What this file does NOT prove
- Exact maximum cardinalities `Phi_1(D_{2n})`, `Phi_2(D_{2n})` for `n = 1..22` and
  `Phi_1(Dic_m)`, `Phi_2(Dic_m)` for `m = 1..9` are computed and independently verified by
  `tools/konu12_dihedral_dicyclic_sidon.py`.
- The finite counterexample/separation checks (`d10_witness_*`, `dic3_witness_*`) use `decide`
  on finite domains; the main universal theorems (`dihedral_sidon1_imp_sidon2`,
  `dihedral_sidon12_iff_sidon1`) do NOT use `decide`.
-/

namespace Konu12DihedralSidon

/-- A quadruple `(a, b, c, d)` contains at most 2 distinct elements (`|{a,b,c,d}| <= 2`). -/
def AtMostTwo {α : Type} (a b c d : α) : Prop :=
  ∃ u v : α, (a = u ∨ a = v) ∧ (b = u ∨ b = v) ∧ (c = u ∨ c = v) ∧ (d = u ∨ d = v)

/-- Elements of the dihedral group `D_{2n}` represented as `(s, i)` for `s^a r^i`. -/
structure D2n (n : Nat) where
  s : Bool
  i : Fin n
  deriving DecidableEq

def dMul {n : Nat} (hn : n > 0) (x y : D2n n) : D2n n :=
  if y.s then
    ⟨xor x.s true, ⟨(y.i.val + (n - x.i.val)) % n, Nat.mod_lt _ hn⟩⟩
  else
    ⟨x.s, ⟨(x.i.val + y.i.val) % n, Nat.mod_lt _ hn⟩⟩

def dInv {n : Nat} (hn : n > 0) (x : D2n n) : D2n n :=
  if x.s then x
  else ⟨false, ⟨(n - x.i.val) % n, Nat.mod_lt _ hn⟩⟩

/-- Babai-Sos (1985) Sidon set of the first kind in `D_{2n}`. -/
def IsSidon1 {n : Nat} (hn : n > 0) (A : D2n n → Prop) : Prop :=
  ∀ x y z w, A x → A y → A z → A w → dMul hn x y = dMul hn z w → AtMostTwo x y z w

/-- Babai-Sos (1985) Sidon set of the second kind in `D_{2n}`. -/
def IsSidon2 {n : Nat} (hn : n > 0) (A : D2n n → Prop) : Prop :=
  ∀ x y z w, A x → A y → A z → A w → dMul hn x (dInv hn y) = dMul hn z (dInv hn w) → AtMostTwo x y z w

private theorem mod_add_sub_swap {n a b c d : Nat}
    (hb : b < n) (hd : d < n)
    (h : (a + (n - b) % n) % n = (c + (n - d) % n) % n) :
    (a + d) % n = (c + b) % n := by
  rw [Nat.add_mod_mod, Nat.add_mod_mod] at h
  have hbd : ((a + (n - b)) + (b + d)) % n = ((c + (n - d)) + (b + d)) % n := by
    rw [Nat.add_mod, h, ← Nat.add_mod]
  have s1 : a + (n - b) + (b + d) = (a + d) + n := by omega
  have s2 : c + (n - d) + (b + d) = (c + b) + n := by omega
  rw [s1, s2, Nat.add_mod_right, Nat.add_mod_right] at hbd
  exact hbd

private theorem mod_sub_eq_sub_swap {n a b c d : Nat}
    (hb : b < n) (hc : c < n)
    (h : (a + (n - b) % n) % n = (d + (n - c)) % n) :
    (c + a) % n = (d + b) % n := by
  rw [Nat.add_mod_mod] at h
  have hbc : ((a + (n - b)) + (b + c)) % n = ((d + (n - c)) + (b + c)) % n := by
    rw [Nat.add_mod, h, ← Nat.add_mod]
  have s1 : a + (n - b) + (b + c) = (c + a) + n := by omega
  have s2 : d + (n - c) + (b + c) = (d + b) + n := by omega
  rw [s1, s2, Nat.add_mod_right, Nat.add_mod_right] at hbc
  exact hbc

/-- Universal Dihedral Implication Theorem: for ALL `n >= 1` and ALL subsets `A ⊆ D_{2n}`,
    every Babai-Sos Sidon set of the 1st kind is automatically a Sidon set of the 2nd kind. -/
theorem dihedral_sidon1_imp_sidon2 {n : Nat} (hn : n > 0) (A : D2n n → Prop)
    (h1 : IsSidon1 hn A) : IsSidon2 hn A := by
  intro x y z w hx hy hz hw hEq
  cases hxs : x.s <;> cases hys : y.s <;> cases hzs : z.s <;> cases hws : w.s
  · -- (false, false, false, false): x*y⁻¹ = z*w⁻¹ => x*w = z*y
    have hmul : dMul hn x w = dMul hn z y := by
      simp only [dMul, dInv, hxs, hys, hzs, hws, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
      have hi : (x.i.val + (n - y.i.val) % n) % n = (z.i.val + (n - w.i.val) % n) % n :=
        congrArg (fun p => p.i.val) hEq
      have hswap := mod_add_sub_swap y.i.isLt w.i.isLt hi
      congr 1
      exact Fin.ext hswap
    rcases h1 x w z y hx hw hz hy hmul with ⟨u, v, hu1, hu2, hu3, hu4⟩
    exact ⟨u, v, hu1, hu4, hu3, hu2⟩
  · simp [dMul, dInv, hxs, hys, hzs, hws] at hEq
  · simp [dMul, dInv, hxs, hys, hzs, hws] at hEq
  · -- (false, false, true, true): x*y⁻¹ = z*w⁻¹ => z*x = w*y
    have hmul : dMul hn z x = dMul hn w y := by
      simp only [dMul, dInv, hxs, hys, hzs, hws, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
      have hi : (x.i.val + (n - y.i.val) % n) % n = (w.i.val + (n - z.i.val)) % n :=
        congrArg (fun p => p.i.val) hEq
      have hswap := mod_sub_eq_sub_swap y.i.isLt z.i.isLt hi
      congr 1
      exact Fin.ext hswap
    rcases h1 z x w y hz hx hw hy hmul with ⟨u, v, hu1, hu2, hu3, hu4⟩
    exact ⟨u, v, hu2, hu4, hu1, hu3⟩
  · simp [dMul, dInv, hxs, hys, hzs, hws] at hEq
  · -- (false, true, false, true): dInv y = y, dInv w = w => x*y = z*w literally
    have hmul : dMul hn x y = dMul hn z w := by
      simpa [dInv, hys, hws] using hEq
    exact h1 x y z w hx hy hz hw hmul
  · -- (false, true, true, false): x*y = w*z
    have hmul : dMul hn x y = dMul hn w z := by
      simp only [dMul, dInv, hxs, hys, hzs, hws, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
      have hi : (y.i.val + (n - x.i.val)) % n = (z.i.val + (n - w.i.val) % n) % n :=
        congrArg (fun p => p.i.val) hEq
      rw [Nat.add_mod_mod] at hi
      congr 1
      exact Fin.ext hi
    rcases h1 x y w z hx hy hw hz hmul with ⟨u, v, hu1, hu2, hu3, hu4⟩
    exact ⟨u, v, hu1, hu2, hu4, hu3⟩
  · simp [dMul, dInv, hxs, hys, hzs, hws] at hEq
  · simp [dMul, dInv, hxs, hys, hzs, hws] at hEq
  · -- (true, false, false, true): y*x = z*w
    have hmul : dMul hn y x = dMul hn z w := by
      simp only [dMul, dInv, hxs, hys, hzs, hws, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
      have hi : (x.i.val + (n - y.i.val) % n) % n = (w.i.val + (n - z.i.val)) % n :=
        congrArg (fun p => p.i.val) hEq
      rw [Nat.add_mod_mod] at hi
      congr 1
      exact Fin.ext hi
    rcases h1 y x z w hy hx hz hw hmul with ⟨u, v, hu1, hu2, hu3, hu4⟩
    exact ⟨u, v, hu2, hu1, hu3, hu4⟩
  · -- (true, false, true, false): y*x = w*z
    have hmul : dMul hn y x = dMul hn w z := by
      simp only [dMul, dInv, hxs, hys, hzs, hws, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
      have hi : (x.i.val + (n - y.i.val) % n) % n = (z.i.val + (n - w.i.val) % n) % n :=
        congrArg (fun p => p.i.val) hEq
      rw [Nat.add_mod_mod, Nat.add_mod_mod] at hi
      congr 1
      exact Fin.ext hi
    rcases h1 y x w z hy hx hw hz hmul with ⟨u, v, hu1, hu2, hu3, hu4⟩
    exact ⟨u, v, hu2, hu1, hu4, hu3⟩
  · simp [dMul, dInv, hxs, hys, hzs, hws] at hEq
  · -- (true, true, false, false): x*z = y*w
    have hmul : dMul hn x z = dMul hn y w := by
      simp only [dMul, dInv, hxs, hys, hzs, hws, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
      have hi : (y.i.val + (n - x.i.val)) % n = (z.i.val + (n - w.i.val) % n) % n :=
        congrArg (fun p => p.i.val) hEq
      have hswap := mod_sub_eq_sub_swap w.i.isLt x.i.isLt hi.symm
      congr 1
      exact Fin.ext hswap
    rcases h1 x z y w hx hz hy hw hmul with ⟨u, v, hu1, hu2, hu3, hu4⟩
    exact ⟨u, v, hu1, hu3, hu2, hu4⟩
  · simp [dMul, dInv, hxs, hys, hzs, hws] at hEq
  · simp [dMul, dInv, hxs, hys, hzs, hws] at hEq
  · -- (true, true, true, true): dInv y = y, dInv w = w => x*y = z*w literally
    have hmul : dMul hn x y = dMul hn z w := by
      simpa [dInv, hys, hws] using hEq
    exact h1 x y z w hx hy hz hw hmul

/-- Corollary: In every `D_{2n}` (`n >= 1`), simultaneous Sidon-1+2 is equivalent to Sidon-1. -/
theorem dihedral_sidon12_iff_sidon1 {n : Nat} (hn : n > 0) (A : D2n n → Prop) :
    (IsSidon1 hn A ∧ IsSidon2 hn A) ↔ IsSidon1 hn A :=
  ⟨fun h => h.1, fun h => ⟨h, dihedral_sidon1_imp_sidon2 hn A h⟩⟩

/-- Decidable checker for `AtMostTwo` on types with `DecidableEq`. -/
def atMostTwoBool {α : Type} [DecidableEq α] (a b c d : α) : Bool :=
  if a == b then (c == a || d == a || c == d)
  else (c == a || c == b) && (d == a || d == b)

theorem atMostTwo_of_bool {α : Type} [DecidableEq α] {a b c d : α}
    (h : atMostTwoBool a b c d = true) : AtMostTwo a b c d := by
  unfold atMostTwoBool at h
  by_cases hab : a = b
  · subst hab
    simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | rfl) | rfl
    · exact ⟨c, d, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨d, c, Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨a, c, Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl⟩
  · have hne : (a == b) = false := beq_false_of_ne hab
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact ⟨a, b, Or.inl rfl, Or.inr rfl, h.1, h.2⟩

/-- Explicit witness in `D_10` (`n=5`): `A = {1, r, s, s r^2}` is Sidon-2 but NOT Sidon-1. -/
abbrev W_D10_list : List (D2n 5) :=
  [⟨false, ⟨0, by omega⟩⟩, ⟨false, ⟨1, by omega⟩⟩, ⟨true, ⟨0, by omega⟩⟩, ⟨true, ⟨2, by omega⟩⟩]

abbrev W_D10 (x : D2n 5) : Prop := x ∈ W_D10_list

theorem d10_witness_is_sidon2 : IsSidon2 (by omega : 5 > 0) W_D10 := by
  have hcheck : W_D10_list.all (fun x => W_D10_list.all (fun y => W_D10_list.all (fun z =>
      W_D10_list.all (fun w =>
        !(dMul (by omega) x (dInv (by omega) y) == dMul (by omega) z (dInv (by omega) w)) ||
        atMostTwoBool x y z w)))) = true := by decide
  intro x y z w hx hy hz hw hEq
  rw [List.all_eq_true] at hcheck
  have h1 := hcheck x hx; rw [List.all_eq_true] at h1
  have h2 := h1 y hy; rw [List.all_eq_true] at h2
  have h3 := h2 z hz; rw [List.all_eq_true] at h3
  have h4 := h3 w hw
  simp only [hEq, beq_self_eq_true, Bool.not_true, Bool.false_or] at h4
  exact atMostTwo_of_bool h4

theorem d10_witness_not_sidon1 : ¬ IsSidon1 (by omega : 5 > 0) W_D10 := by
  intro h1
  let r1 : D2n 5 := ⟨false, ⟨1, by omega⟩⟩
  let s0 : D2n 5 := ⟨true, ⟨0, by omega⟩⟩
  let s2 : D2n 5 := ⟨true, ⟨2, by omega⟩⟩
  have hEq : dMul (by omega) r1 r1 = dMul (by omega) s0 s2 := by decide
  have h2 := h1 r1 r1 s0 s2 (by decide) (by decide) (by decide) (by decide) hEq
  rcases h2 with ⟨u, v, hr1, _, hs0, hs2⟩
  rcases hr1 with rfl | rfl
  · rcases hs0 with h0 | rfl
    · exact absurd h0 (by decide)
    · rcases hs2 with h2a | h2b
      · exact absurd h2a (by decide)
      · exact absurd h2b (by decide)
  · rcases hs0 with rfl | h0
    · rcases hs2 with h2a | h2b
      · exact absurd h2a (by decide)
      · exact absurd h2b (by decide)
    · exact absurd h0 (by decide)

/-- Dicyclic group `Dic_m` of order `4m`: `s^2 = r^m`, `r^{2m} = 1`, `s r s⁻¹ = r⁻¹`. -/
structure Dic (m : Nat) where
  s : Bool
  i : Fin (2 * m)
  deriving DecidableEq

def qMul {m : Nat} (hm : m > 0) (x y : Dic m) : Dic m :=
  have hpos : 0 < 2 * m := by omega
  if y.s then
    if x.s then
      ⟨false, ⟨(m + y.i.val + (2 * m - x.i.val)) % (2 * m), Nat.mod_lt _ hpos⟩⟩
    else
      ⟨true, ⟨(y.i.val + (2 * m - x.i.val)) % (2 * m), Nat.mod_lt _ hpos⟩⟩
  else
    ⟨x.s, ⟨(x.i.val + y.i.val) % (2 * m), Nat.mod_lt _ hpos⟩⟩

def qInv {m : Nat} (hm : m > 0) (x : Dic m) : Dic m :=
  have hpos : 0 < 2 * m := by omega
  if x.s then
    ⟨true, ⟨(x.i.val + m) % (2 * m), Nat.mod_lt _ hpos⟩⟩
  else
    ⟨false, ⟨(2 * m - x.i.val) % (2 * m), Nat.mod_lt _ hpos⟩⟩

def IsDicSidon1 {m : Nat} (hm : m > 0) (A : Dic m → Prop) : Prop :=
  ∀ x y z w, A x → A y → A z → A w → qMul hm x y = qMul hm z w → AtMostTwo x y z w

def IsDicSidon2 {m : Nat} (hm : m > 0) (A : Dic m → Prop) : Prop :=
  ∀ x y z w, A x → A y → A z → A w → qMul hm x (qInv hm y) = qMul hm z (qInv hm w) → AtMostTwo x y z w

/-- Explicit witness in `Dic_3` (order 12): `B = {1, r, r^4, s}` is Sidon-1 but NOT Sidon-2. -/
abbrev W_Dic3_list : List (Dic 3) :=
  [⟨false, ⟨0, by omega⟩⟩, ⟨false, ⟨1, by omega⟩⟩, ⟨false, ⟨4, by omega⟩⟩, ⟨true, ⟨0, by omega⟩⟩]

abbrev W_Dic3 (x : Dic 3) : Prop := x ∈ W_Dic3_list

theorem dic3_witness_is_sidon1 : IsDicSidon1 (by omega : 3 > 0) W_Dic3 := by
  have hcheck : W_Dic3_list.all (fun x => W_Dic3_list.all (fun y => W_Dic3_list.all (fun z =>
      W_Dic3_list.all (fun w =>
        !(qMul (by omega) x y == qMul (by omega) z w) ||
        atMostTwoBool x y z w)))) = true := by decide
  intro x y z w hx hy hz hw hEq
  rw [List.all_eq_true] at hcheck
  have h1 := hcheck x hx; rw [List.all_eq_true] at h1
  have h2 := h1 y hy; rw [List.all_eq_true] at h2
  have h3 := h2 z hz; rw [List.all_eq_true] at h3
  have h4 := h3 w hw
  simp only [hEq, beq_self_eq_true, Bool.not_true, Bool.false_or] at h4
  exact atMostTwo_of_bool h4

theorem dic3_witness_not_sidon2 : ¬ IsDicSidon2 (by omega : 3 > 0) W_Dic3 := by
  intro h2
  let r1 : Dic 3 := ⟨false, ⟨1, by omega⟩⟩
  let r4 : Dic 3 := ⟨false, ⟨4, by omega⟩⟩
  let s0 : Dic 3 := ⟨true, ⟨0, by omega⟩⟩
  have hEq : qMul (by omega) r1 (qInv (by omega) s0) = qMul (by omega) s0 (qInv (by omega) r4) := by decide
  have h := h2 r1 s0 s0 r4 (by decide) (by decide) (by decide) (by decide) hEq
  rcases h with ⟨u, v, hr1, hs0, _, hr4⟩
  rcases hr1 with rfl | rfl
  · rcases hs0 with h0 | rfl
    · exact absurd h0 (by decide)
    · rcases hr4 with h4a | h4b
      · exact absurd h4a (by decide)
      · exact absurd h4b (by decide)
  · rcases hs0 with rfl | h0
    · rcases hr4 with h4a | h4b
      · exact absurd h4a (by decide)
      · exact absurd h4b (by decide)
    · exact absurd h0 (by decide)

#print axioms dihedral_sidon1_imp_sidon2
#print axioms dihedral_sidon12_iff_sidon1
#print axioms d10_witness_is_sidon2
#print axioms d10_witness_not_sidon1
#print axioms dic3_witness_is_sidon1
#print axioms dic3_witness_not_sidon2

end Konu12DihedralSidon
