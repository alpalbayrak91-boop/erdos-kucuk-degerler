/-!
# Zero Forcing Edge-Addition Lipschitz Bounds (Universal, Pure-Init Lean 4.36.0)

## What this file proves
For ANY vertex type `V` and ANY undirected graph relation `adj : V → V → Prop`
and ANY pair `u v : V`:
Let `adjPlus adj u v x y := adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)`.
We define synchronous/stepwise zero-forcing closure `zfIter adj S k` (set of
vertices colored blue after at most `k` forcing steps from initial set `S`).
1. `zfIter_step_mono`, `zfIter_le_mono`, `zfIter_subset_mono`: monotonicity of `zfIter`
   in step count `k` and initial set `S`.
2. `zfIter_add_edge_of_order` and `zf_add_edge_upper`: if `S` forces `V` in `adj`,
   then EITHER `ins v S` OR `ins u S` forces `V` in `adjPlus adj u v`.
   Hence `Z(G + e) ≤ Z(G) + 1` universally for all graphs.
3. `zfIter_del_edge_of_order` and `zf_del_edge_upper`: if `S` forces `V` in
   `adjPlus adj u v`, then EITHER `ins v S` OR `ins u S` forces `V` in `adj`.
   Hence `Z(G) ≤ Z(G + e) + 1`, i.e., `Z(G) - 1 ≤ Z(G + e)` universally for all graphs.

## What this file does NOT prove
- It does not formalize the finite enumeration of the 235 unlabeled trees on n=11 vertices
  (verified independently in Python in `hakem/hakem_eylem60519_zf_n11.py`).
- It uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); no `sorry`.
-/

namespace ZeroForcingLipschitz

/-- One synchronous zero-forcing step: `w` is blue at step `k+1` if it was already blue,
    or some blue vertex `p` is adjacent to `w` and has no other white neighbor. -/
def zfStep {V : Type} (adj : V → V → Prop) (B : V → Prop) (w : V) : Prop :=
  B w ∨ ∃ p : V, B p ∧ adj p w ∧ ∀ z : V, adj p z → ¬ B z → z = w

/-- `zfIter adj S k` is the set of vertices blue after `k` synchronous steps starting from `S`. -/
def zfIter {V : Type} (adj : V → V → Prop) (S : V → Prop) : Nat → (V → Prop)
  | 0 => S
  | k + 1 => zfStep adj (zfIter adj S k)

/-- `S` is a zero-forcing set of `(V, adj)` if every vertex becomes blue in finitely many steps. -/
def IsZF {V : Type} (adj : V → V → Prop) (S : V → Prop) : Prop :=
  ∀ w : V, ∃ k : Nat, zfIter adj S k w

/-- Graph obtained by adding edge `{u, v}` to `adj`. -/
def adjPlus {V : Type} (adj : V → V → Prop) (u v : V) (x y : V) : Prop :=
  adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- Set insertion `insert a S`. -/
def ins {V : Type} (a : V) (S : V → Prop) (x : V) : Prop :=
  x = a ∨ S x

theorem zfIter_step_mono {V : Type} (adj : V → V → Prop) (S : V → Prop) {k : Nat} {w : V}
    (h : zfIter adj S k w) : zfIter adj S (k + 1) w :=
  Or.inl h

theorem zfIter_le_mono {V : Type} (adj : V → V → Prop) (S : V → Prop) {j k : Nat}
    (hjk : j ≤ k) {w : V} (h : zfIter adj S j w) : zfIter adj S k w := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem zfIter_subset_mono {V : Type} (adj : V → V → Prop) {S T : V → Prop}
    (hST : ∀ x, S x → T x) (k : Nat) {w : V} (h : zfIter adj S k w) :
    zfIter adj T k w := by
  induction k generalizing w with
  | zero => exact hST w h
  | succ k ih =>
    cases h with
    | inl hw => exact Or.inl (ih hw)
    | inr hex =>
      rcases hex with ⟨p, hp, hadj, huniq⟩
      by_cases hTw : zfIter adj T k w
      · exact Or.inl hTw
      · refine Or.inr ⟨p, ih hp, hadj, ?_⟩
        intro z hzp hnotTz
        exact huniq z hzp (fun hSz => hnotTz (ih hSz))

theorem zfIter_add_edge_of_order {V : Type} (adj : V → V → Prop) (S : V → Prop) (u v : V)
    (hord : ∀ k : Nat, zfIter adj S k v → zfIter adj S k u)
    (k : Nat) {w : V} (hw : zfIter adj S k w) :
    zfIter (adjPlus adj u v) (ins v S) k w := by
  induction k generalizing w with
  | zero => exact Or.inr hw
  | succ k ih =>
    cases hw with
    | inl hwk => exact Or.inl (ih hwk)
    | inr hex =>
      rcases hex with ⟨p, hp, hadj, huniq⟩
      by_cases hbw : zfIter (adjPlus adj u v) (ins v S) k w
      · exact Or.inl hbw
      · refine Or.inr ⟨p, ih hp, Or.inl hadj, ?_⟩
        intro z hzp hnotBz
        rcases hzp with hG | ⟨hpu, hzv⟩ | ⟨hpv, hzu⟩
        · exact huniq z hG (fun hSz => hnotBz (ih hSz))
        · have hv0 : zfIter (adjPlus adj u v) (ins v S) 0 z := Or.inl hzv
          exact False.elim (hnotBz (zfIter_le_mono _ _ (Nat.zero_le k) hv0))
        · have hu : zfIter adj S k u := hord k (hpv ▸ hp)
          exact False.elim (hnotBz (ih (hzu ▸ hu)))

theorem zf_add_edge_upper {V : Type} (adj : V → V → Prop) (S : V → Prop) (u v : V)
    (hS : IsZF adj S) :
    IsZF (adjPlus adj u v) (ins v S) ∨ IsZF (adjPlus adj u v) (ins u S) := by
  by_cases hord : ∀ k : Nat, zfIter adj S k v → zfIter adj S k u
  · left
    intro w
    rcases hS w with ⟨k, hk⟩
    exact ⟨k, zfIter_add_edge_of_order adj S u v hord k hk⟩
  · right
    have hord' : ∀ k : Nat, zfIter adj S k u → zfIter adj S k v := by
      have hex : ∃ k0 : Nat, zfIter adj S k0 v ∧ ¬ zfIter adj S k0 u := by
        exact Classical.byContradiction (fun hnot => hord (fun k hkv =>
          Classical.byContradiction (fun hnu => hnot ⟨k, hkv, hnu⟩)))
      rcases hex with ⟨k0, hk0v, hk0nu⟩
      intro k hku
      by_cases hle : k0 ≤ k
      · exact zfIter_le_mono adj S hle hk0v
      · have hlt : k ≤ k0 := Nat.le_of_lt (Nat.gt_of_not_le hle)
        exact False.elim (hk0nu (zfIter_le_mono adj S hlt hku))
    intro w
    rcases hS w with ⟨k, hk⟩
    have hsym : ∀ x y, adjPlus adj v u x y → adjPlus adj u v x y := by
      intro x y h
      rcases h with h1 | ⟨h2, h3⟩ | ⟨h4, h5⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inr ⟨h2, h3⟩)
      · exact Or.inr (Or.inl ⟨h4, h5⟩)
    have hvu := zfIter_add_edge_of_order adj S v u hord' k hk
    have heq : adjPlus adj v u = adjPlus adj u v := by
      funext x y
      exact propext ⟨hsym x y, fun h => by
        rcases h with h1 | ⟨h2, h3⟩ | ⟨h4, h5⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨h2, h3⟩)
        · exact Or.inr (Or.inl ⟨h4, h5⟩)⟩
    exact ⟨k, heq ▸ hvu⟩

theorem zfIter_del_edge_of_order {V : Type} (adj : V → V → Prop) (S : V → Prop) (u v : V)
    (hord : ∀ k : Nat, zfIter (adjPlus adj u v) S k v → zfIter (adjPlus adj u v) S k u)
    (k : Nat) {w : V} (hw : zfIter (adjPlus adj u v) S k w) :
    zfIter adj (ins v S) k w := by
  induction k generalizing w with
  | zero => exact Or.inr hw
  | succ k ih =>
    cases hw with
    | inl hwk => exact Or.inl (ih hwk)
    | inr hex =>
      rcases hex with ⟨p, hp, hadj, huniq⟩
      by_cases hbw : zfIter adj (ins v S) k w
      · exact Or.inl hbw
      · rcases hadj with hG | ⟨hpu, hwv⟩ | ⟨hpv, hwu⟩
        · refine Or.inr ⟨p, ih hp, hG, ?_⟩
          intro z hzp hnotBz
          exact huniq z (Or.inl hzp) (fun hSz => hnotBz (ih hSz))
        · have hv0 : zfIter adj (ins v S) 0 w := Or.inl hwv
          exact Or.inl (zfIter_le_mono adj (ins v S) (Nat.zero_le k) hv0)
        · have hu : zfIter (adjPlus adj u v) S k u := hord k (hpv ▸ hp)
          exact Or.inl (ih (hwu ▸ hu))

theorem zf_del_edge_upper {V : Type} (adj : V → V → Prop) (S : V → Prop) (u v : V)
    (hS : IsZF (adjPlus adj u v) S) :
    IsZF adj (ins v S) ∨ IsZF adj (ins u S) := by
  by_cases hord : ∀ k : Nat, zfIter (adjPlus adj u v) S k v → zfIter (adjPlus adj u v) S k u
  · left
    intro w
    rcases hS w with ⟨k, hk⟩
    exact ⟨k, zfIter_del_edge_of_order adj S u v hord k hk⟩
  · right
    have hord' : ∀ k : Nat, zfIter (adjPlus adj u v) S k u → zfIter (adjPlus adj u v) S k v := by
      have hex : ∃ k0 : Nat, zfIter (adjPlus adj u v) S k0 v ∧ ¬ zfIter (adjPlus adj u v) S k0 u := by
        exact Classical.byContradiction (fun hnot => hord (fun k hkv =>
          Classical.byContradiction (fun hnu => hnot ⟨k, hkv, hnu⟩)))
      rcases hex with ⟨k0, hk0v, hk0nu⟩
      intro k hku
      by_cases hle : k0 ≤ k
      · exact zfIter_le_mono _ _ hle hk0v
      · have hlt : k ≤ k0 := Nat.le_of_lt (Nat.gt_of_not_le hle)
        exact False.elim (hk0nu (zfIter_le_mono _ _ hlt hku))
    have heq : adjPlus adj u v = adjPlus adj v u := by
      funext x y
      exact propext ⟨fun h => by rcases h with h1 | ⟨h2, h3⟩ | ⟨h4, h5⟩; exact Or.inl h1; exact Or.inr (Or.inr ⟨h2, h3⟩); exact Or.inr (Or.inl ⟨h4, h5⟩),
                     fun h => by rcases h with h1 | ⟨h2, h3⟩ | ⟨h4, h5⟩; exact Or.inl h1; exact Or.inr (Or.inr ⟨h2, h3⟩); exact Or.inr (Or.inl ⟨h4, h5⟩)⟩
    intro w
    rcases hS w with ⟨k, hk⟩
    exact ⟨k, zfIter_del_edge_of_order adj S v u (heq ▸ hord') k (heq ▸ hk)⟩

#print axioms zfIter_step_mono
#print axioms zfIter_le_mono
#print axioms zfIter_subset_mono
#print axioms zfIter_add_edge_of_order
#print axioms zf_add_edge_upper
#print axioms zfIter_del_edge_of_order
#print axioms zf_del_edge_upper

end ZeroForcingLipschitz
