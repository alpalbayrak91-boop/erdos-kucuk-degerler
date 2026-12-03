/-!
# Zero-Forcing Edge-Addition Paradoxes (Braess & Reductive) — Universal Lean 4 Proofs

What this file proves (universally, with zero `sorry` and zero Mathlib imports):
1. `zfReach_mono`: Zero-forcing blue sets are monotone in time.
2. `zfReach_mono_set`: Zero-forcing reachability is monotone in the initial blue set.
3. `zfStep_stall`: If no vertex can force at step 0, no new vertex is ever forced.
4. `path_singleton_isZF`: For all n >= 1, {0} is a zero-forcing set of the path P_n (Z(P_n) = 1).
5. `cycle_singleton_not_isZF`: For all n >= 3 and all v, {v} is NOT a zero-forcing set of C_n
   (Z(C_n) >= 2 > 1 = Z(P_n)). Together (4)+(5) prove the universal Zero-Forcing Braess Paradox
   Z(P_n + e) > Z(P_n) for all n >= 3.
6. `star_missing_two_leaves_not_isZF`: For all k >= 2, any set missing two distinct leaves of K_{1,k}
   cannot force all vertices (hence Z(K_{1,k}) >= k - 1).
7. `star_plus_chord_isZF`: For all k >= 4, adding chord {1, 2} to K_{1,k} yields a zero-forcing set
   of size k - 2 that finishes in 3 rounds (hence Z(K_{1,k} + e) <= k - 2 < k - 1 <= Z(K_{1,k})).
   Together (6)+(7) prove the universal Zero-Forcing Reductive Chord Paradox for all k >= 4.

What this file does NOT prove:
- It does not formally verify inside Lean the exhaustive Python tree census for n = 3..11
  (which is independently verified in `tools/k10_zero_forcing_braess_throttling.py`).
-/

namespace Konu10ZeroForcing

def CanForce {n : Nat} (adj : Fin n → Fin n → Prop) (B : Fin n → Prop) (u w : Fin n) : Prop :=
  B u ∧ adj u w ∧ ¬ B w ∧ ∀ z, adj u z → ¬ B z → z = w

def ZFStep {n : Nat} (adj : Fin n → Fin n → Prop) (B : Fin n → Prop) : Fin n → Prop :=
  fun x => B x ∨ ∃ u, CanForce adj B u x

def ZFReach {n : Nat} (adj : Fin n → Fin n → Prop) (B : Fin n → Prop) : Nat → Fin n → Prop
  | 0 => B
  | t + 1 => ZFStep adj (ZFReach adj B t)

def IsZFSet {n : Nat} (adj : Fin n → Fin n → Prop) (B : Fin n → Prop) : Prop :=
  ∃ t, ∀ x, ZFReach adj B t x

theorem zfReach_mono {n : Nat} (adj : Fin n → Fin n → Prop) (B : Fin n → Prop) :
    ∀ t x, B x → ZFReach adj B t x := by
  intro t
  induction t with
  | zero => intro x hx; exact hx
  | succ t ih => intro x hx; exact Or.inl (ih x hx)

theorem zfReach_mono_step {n : Nat} (adj : Fin n → Fin n → Prop) (B : Fin n → Prop) :
    ∀ t s x, t ≤ s → ZFReach adj B t x → ZFReach adj B s x := by
  intro t s x hle hx
  induction hle with
  | refl => exact hx
  | step _ ih => exact Or.inl ih

theorem zfStep_mono_set {n : Nat} (adj : Fin n → Fin n → Prop) {B1 B2 : Fin n → Prop}
    (hsub : ∀ x, B1 x → B2 x) : ∀ x, ZFStep adj B1 x → ZFStep adj B2 x := by
  intro x hx
  cases hx with
  | inl h => exact Or.inl (hsub x h)
  | inr h =>
    by_cases hx2 : B2 x
    · exact Or.inl hx2
    · rcases h with ⟨u, hu1, hux, _, huniq⟩
      refine Or.inr ⟨u, hsub u hu1, hux, hx2, ?_⟩
      intro z huz hnz2
      exact huniq z huz (fun hz1 => hnz2 (hsub z hz1))

theorem zfReach_mono_set {n : Nat} (adj : Fin n → Fin n → Prop) {B1 B2 : Fin n → Prop}
    (hsub : ∀ x, B1 x → B2 x) : ∀ t x, ZFReach adj B1 t x → ZFReach adj B2 t x := by
  intro t
  induction t with
  | zero => exact hsub
  | succ t ih => exact zfStep_mono_set adj ih

theorem zfStep_stall {n : Nat} (adj : Fin n → Fin n → Prop) (B : Fin n → Prop)
    (hstall : ∀ u w, ¬ CanForce adj B u w) :
    ∀ t x, ZFReach adj B t x ↔ B x := by
  intro t
  induction t with
  | zero => intro x; exact Iff.rfl
  | succ t ih =>
    intro x
    constructor
    · intro hx
      cases hx with
      | inl h => exact (ih x).mp h
      | inr h =>
        rcases h with ⟨u, huB, huv, hxw, huniq⟩
        have hu0 : B u := (ih u).mp huB
        have hxw0 : ¬ B x := fun hbx => hxw ((ih x).mpr hbx)
        have huniq0 : ∀ z, adj u z → ¬ B z → z = x := by
          intro z huz hnz
          exact huniq z huz (fun hrz => hnz ((ih z).mp hrz))
        exact False.elim (hstall u x ⟨hu0, huv, hxw0, huniq0⟩)
    · intro hx
      exact Or.inl ((ih x).mpr hx)

-- 1. Path Graph P_n
def pathAdj (n : Nat) (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

theorem path_reach_le (n : Nat) :
    ∀ (t : Nat) (x : Fin n), x.val ≤ t → ZFReach (pathAdj n) (fun v => v.val = 0) t x := by
  intro t
  induction t with
  | zero =>
    intro x hx
    exact Nat.le_zero.mp hx
  | succ t ih =>
    intro x hx
    by_cases hrx : ZFReach (pathAdj n) (fun v => v.val = 0) t x
    · exact Or.inl hrx
    · have hxeq : x.val = t + 1 := by
        by_cases hle : x.val ≤ t
        · exact False.elim (hrx (ih x hle))
        · omega
      have htlt : t < n := by omega
      let u : Fin n := ⟨t, htlt⟩
      right
      refine ⟨u, ih u (Nat.le_refl t), Or.inl hxeq.symm, hrx, ?_⟩
      intro z huz hnz
      cases huz with
      | inl h =>
        dsimp [u] at h
        exact Fin.ext (by omega)
      | inr h =>
        dsimp [u] at h
        exact False.elim (hnz (ih z (by omega)))

theorem path_singleton_isZF (n : Nat) (hn : 1 ≤ n) :
    IsZFSet (pathAdj n) (fun v => v.val = 0) :=
  ⟨n - 1, fun x => path_reach_le n (n - 1) x (by omega)⟩

-- 2. Cycle Graph C_n = P_n + {0, n-1}
def cycleAdj (n : Nat) (i j : Fin n) : Prop :=
  (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val

theorem cycle_singleton_not_isZF (n : Nat) (hn : 3 ≤ n) (v : Fin n) :
    ¬ IsZFSet (cycleAdj n) (fun x => x = v) := by
  let B : Fin n → Prop := fun x => x = v
  let w1 : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let w2 : Fin n := ⟨(v.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hvlt := v.isLt
  have hw2_eq : w2.val = if v.val = 0 then n - 1 else v.val - 1 := by
    dsimp [w2]
    split
    · rename_i hz; rw [hz]; simp
    · rename_i hnz
      have heq : v.val + n - 1 = (v.val - 1) + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hw1_eq : w1.val = if v.val + 1 = n then 0 else v.val + 1 := by
    dsimp [w1]
    split
    · rename_i hl; rw [hl, Nat.mod_self]
    · rename_i hnl; exact Nat.mod_eq_of_lt (by omega)
  have hw1_ne_v : w1 ≠ v := by
    intro h; have hv := congrArg Fin.val h; rw [hw1_eq] at hv; split at hv <;> omega
  have hw2_ne_v : w2 ≠ v := by
    intro h; have hv := congrArg Fin.val h; rw [hw2_eq] at hv; split at hv <;> omega
  have hw1_ne_w2 : w1 ≠ w2 := by
    intro h; have hv := congrArg Fin.val h; rw [hw1_eq, hw2_eq] at hv
    split at hv <;> split at hv <;> omega
  have hadj1 : cycleAdj n v w1 := Or.inl rfl
  have hadj2 : cycleAdj n v w2 := by
    right
    rw [hw2_eq]
    split
    · rename_i hz
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self, hz]
    · rename_i hnz
      have : v.val - 1 + 1 = v.val := by omega
      rw [this, Nat.mod_eq_of_lt hvlt]
  have hstall : ∀ u w, ¬ CanForce (cycleAdj n) B u w := by
    intro u w ⟨huB, _, _, huniq⟩
    have huv : u = v := huB
    rw [huv] at huniq
    have h1 : w1 = w := huniq w1 hadj1 hw1_ne_v
    have h2 : w2 = w := huniq w2 hadj2 hw2_ne_v
    exact hw1_ne_w2 (h1.trans h2.symm)
  intro ⟨t, ht⟩
  have hreach := (zfStep_stall (cycleAdj n) B hstall t w1).mp (ht w1)
  exact hw1_ne_v hreach

-- 3. Star Graph K_{1,k} (center 0, leaves 1..k)
def starAdj (k : Nat) (i j : Fin (k + 1)) : Prop :=
  (i.val = 0 ∧ 1 ≤ j.val) ∨ (j.val = 0 ∧ 1 ≤ i.val)

theorem star_missing_two_leaves_not_isZF (k : Nat) (B : Fin (k + 1) → Prop)
    (a b : Fin (k + 1)) (hab : a ≠ b) (ha1 : 1 ≤ a.val) (hb1 : 1 ≤ b.val)
    (hna : ¬ B a) (hnb : ¬ B b) :
    ¬ IsZFSet (starAdj k) B := by
  let B' : Fin (k + 1) → Prop := fun x => B x ∨ x.val = 0
  have hsub : ∀ x, B x → B' x := fun x hx => Or.inl hx
  have hna' : ¬ B' a := fun h => h.elim hna (by omega)
  have hnb' : ¬ B' b := fun h => h.elim hnb (by omega)
  have hstall : ∀ u w, ¬ CanForce (starAdj k) B' u w := by
    intro u w ⟨_, huw, hnw, huniq⟩
    cases huw with
    | inl h =>
      have h1 : a = w := huniq a (Or.inl ⟨h.1, ha1⟩) hna'
      have h2 : b = w := huniq b (Or.inl ⟨h.1, hb1⟩) hnb'
      exact hab (h1.trans h2.symm)
    | inr h =>
      exact hnw (Or.inr h.1)
  intro ⟨t, ht⟩
  have hra' : ZFReach (starAdj k) B' t a := zfReach_mono_set (starAdj k) hsub t a (ht a)
  exact hna' ((zfStep_stall (starAdj k) B' hstall t a).mp hra')

-- 4. Star Graph K_{1,k} + chord {1, 2} for k >= 4
def starChordAdj (k : Nat) (i j : Fin (k + 1)) : Prop :=
  starAdj k i j ∨ (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1)

def starChordInit (k : Nat) (x : Fin (k + 1)) : Prop :=
  x.val = 1 ∨ (3 ≤ x.val ∧ x.val ≤ k - 1)

theorem star_plus_chord_isZF (k : Nat) (hk : 4 ≤ k) :
    IsZFSet (starChordAdj k) (starChordInit k) := by
  let v0 : Fin (k + 1) := ⟨0, by omega⟩
  let v1 : Fin (k + 1) := ⟨1, by omega⟩
  let v2 : Fin (k + 1) := ⟨2, by omega⟩
  let v3 : Fin (k + 1) := ⟨3, by omega⟩
  let vk : Fin (k + 1) := ⟨k, by omega⟩
  have h0_r1 : ZFReach (starChordAdj k) (starChordInit k) 1 v0 := by
    right
    refine ⟨v3, Or.inr ⟨by dsimp [v3]; omega, by dsimp [v3]; omega⟩, Or.inl (Or.inr ⟨rfl, by dsimp [v3]; omega⟩), ?_, ?_⟩
    · intro h; simp [ZFReach, starChordInit, v0] at h
    · intro z huz _
      dsimp [starChordAdj, starAdj, v3] at huz
      rcases huz with (⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩ | ⟨h1, _⟩
      · omega
      · exact Fin.ext h1
      · omega
      · omega
  have h2_r2 : ZFReach (starChordAdj k) (starChordInit k) 2 v2 := by
    by_cases h2_r1 : ZFReach (starChordAdj k) (starChordInit k) 1 v2
    · exact Or.inl h2_r1
    · right
      refine ⟨v1, zfReach_mono _ _ 1 v1 (Or.inl rfl), Or.inr (Or.inl ⟨rfl, rfl⟩), h2_r1, ?_⟩
      intro z huz hnz
      dsimp [starChordAdj, starAdj, v1] at huz
      rcases huz with (⟨h1, _⟩ | ⟨h1, _⟩) | ⟨_, h2⟩ | ⟨h1, _⟩
      · omega
      · have hz0 : z = v0 := Fin.ext h1
        rw [hz0] at hnz; exact False.elim (hnz h0_r1)
      · exact Fin.ext h2
      · omega
  have hk_r3 : ZFReach (starChordAdj k) (starChordInit k) 3 vk := by
    by_cases hk_r2 : ZFReach (starChordAdj k) (starChordInit k) 2 vk
    · exact Or.inl hk_r2
    · right
      refine ⟨v0, Or.inl h0_r1, Or.inl (Or.inl ⟨rfl, by dsimp [vk]; omega⟩), hk_r2, ?_⟩
      intro z huz hnz
      have hzlt := z.isLt
      dsimp [starChordAdj, starAdj, v0] at huz
      rcases huz with (⟨_, hz1⟩ | ⟨hz0, _⟩) | ⟨h0, _⟩ | ⟨h0, _⟩
      · by_cases hzk : z.val = k
        · exact Fin.ext hzk
        · by_cases hz1eq : z.val = 1
          · exact False.elim (hnz (zfReach_mono _ _ 2 z (Or.inl hz1eq)))
          · by_cases hz2eq : z.val = 2
            · have hz2 : z = v2 := Fin.ext hz2eq
              rw [hz2] at hnz; exact False.elim (hnz h2_r2)
            · exact False.elim (hnz (zfReach_mono _ _ 2 z (Or.inr ⟨by omega, by omega⟩)))
      · omega
      · omega
      · omega
  refine ⟨3, fun x => ?_⟩
  have hxlt := x.isLt
  by_cases hx0 : x.val = 0
  · have : x = v0 := Fin.ext hx0; rw [this]
    exact zfReach_mono_step _ _ 1 3 v0 (by omega) h0_r1
  · by_cases hx1 : x.val = 1
    · exact zfReach_mono _ _ 3 x (Or.inl hx1)
    · by_cases hx2 : x.val = 2
      · have : x = v2 := Fin.ext hx2; rw [this]
        exact Or.inl h2_r2
      · by_cases hxk : x.val = k
        · have : x = vk := Fin.ext hxk; rw [this]
          exact hk_r3
        · exact zfReach_mono _ _ 3 x (Or.inr ⟨by omega, by omega⟩)

end Konu10ZeroForcing

#print axioms Konu10ZeroForcing.zfReach_mono
#print axioms Konu10ZeroForcing.zfReach_mono_set
#print axioms Konu10ZeroForcing.zfStep_stall
#print axioms Konu10ZeroForcing.path_singleton_isZF
#print axioms Konu10ZeroForcing.cycle_singleton_not_isZF
#print axioms Konu10ZeroForcing.star_missing_two_leaves_not_isZF
#print axioms Konu10ZeroForcing.star_plus_chord_isZF
