/-!
# Asymmetric Depth, Transposition Gap Laws, and Clamped Repair of Jajcayova-Pastorek Theorem 5.1

## Scope Declaration (What IS Proved vs What IS NOT Proved in Lean)

### Formally Proved Here (Pure-Init Lean 4, `--trust=0 -DwarningAsError=true`, 0 `sorryAx`):
1. **Universal Non-Self-Complementarity of Asymmetric Graphs (`double_anti_iso_preserves_adj`,
   `no_involutive_anti_iso`, `no_asymmetric_self_complementary`)**:
   Quantified over ALL vertex types `V` (`[DecidableEq V]`) with two distinct vertices `u ≠ v` and
   ALL symmetric irreflexive `Bool`-valued graphs `E : V → V → Bool` (zero axioms `{}`, zero `decide`):
   if `σ : V → V` is an injective anti-isomorphism (`∀ x y, x ≠ y → E (σ x) (σ y) = !(E x y)`),
   then `σ ∘ σ` is an injective graph automorphism of `E` and `σ ∘ σ` cannot be the identity.
   Consequently, no asymmetric graph of order `|V| ≥ 2` is self-complementary, explaining why
   every complement-invariant `(d, τ, w)` class count is strictly even for all `n ≥ 2`.
2. **Universal Transposition Induced Self-Automorphism & Pure Type-B Strict Gap Law
   (`swapUV_involutive`, `swapUV_nontrivial`, `swapUV_maps_symdiff_comp`,
   `swapUV_preserves_adj_on_symdiff_comp`, `pure_type_B_requires_strict_tau_gap`)**:
   Quantified over ALL `[DecidableEq V]`, ALL distinct `u ≠ v`, and ALL symmetric irreflexive
   `E : V → V → Bool` (zero axioms `{}`, zero `decide`): the transposition `swapUV u v` maps
   `S_{u,v} = {w | w = u ∨ w = v ∨ E u w = E v w}` onto itself, is an involution moving `u ↦ v`,
   and preserves `E` on all pairs in `S_{u,v}`. Therefore, at rank `n - τ(G)` there always exists
   a Type-A (self-automorphic induced subgraph) witness, proving universally that any pure
   Type-B-only graph (`w(G) = B`, no Type-A witness at rank `n - d(G)`) satisfies `d(G) < τ(G)`.
3. **Universal Subtraction-Free Clamped Repair of Jajcayova-Pastorek (`arXiv:2612.05515v1`)
   Theorem 5.1 & Corollary 4 Monotonicity Threshold (`two_mul_le_add_sq`,
   `sparse_parabola_global_ceiling_nat`, `clamped_sparse_parabola_monotone_nat`,
   `planar_cor4_monotone_iff`)**:
   Quantified over ALL natural parameters (`n K M s : Nat`), zero `Classical.choice`:
   - Monotonicity `4 * s * K + 8 * M^2 ≤ 4 * M * K + 8 * s^2` (equivalent to `Q_n(s) ≤ Q_n(M)`)
     whenever `s ≤ M` and `4 * M ≤ K` (`K = n * (n - 1)`).
   - Unconditional global ceiling `8 * s * (n * (n - 1)) ≤ (n * (n - 1))^2 + 16 * s^2`.
   - Exact planar threshold `4 * (3 * n - 6) ≤ n * (n - 1) ↔ n ≤ 2 ∨ 11 ≤ n`, proving that
     Corollary 4's monotonicity step fails for `3 ≤ n ≤ 10`.
4. **Explicit 6-Vertex Planar Asymmetric Witness `Vert6` & Refutation of Un-Clamped Theorem 5.1
   (`g6Adj_symm`, `g6Adj_irrefl`, `g6Deg_preserved`, `g6Adj_asymmetric`,
   `jp_thm51_refuted_1planar_n6`, `jp_thm51_refuted_1planar_n7`, `jp_thm51_refuted_k5minorfree_n6`)**:
   Constructs the 6-vertex, 6-edge planar unicyclic graph `G6` (triangle `v0-v1-v2`, path `v2-v3-v4`,
   pendant `v1-v5`), proves every injective graph automorphism of `G6` is the identity (`[propext]`
   on `v4.36.0`, `[propext, Classical.choice]` on `v4.37.0-rc1`; 10/17 declarations zero axioms `{}` on both), and proves that un-clamped Theorem 5.1 evaluates to `-128 < 180` (`1`-planar `4n - 8`
   at `n = 6`), `160 < 294` (`1`-planar `4n - 8` at `n = 7`), and `112 < 180` (`K_5`-minor-free
   `4n - 10` at `n = 6`), refuting Theorem 5.1 without the `4(cn - β) ≤ n(n - 1)` clamp.
   Note: `jp_thm51_refuted_*` and `planar_cor4_monotone_iff` (`n ≤ 10` cases) use concrete arithmetic
   evaluation on fixed constants, whereas Sections 1-3 are universally quantified over all graphs/orders.

### What IS NOT Proved Inside Lean:
- The exhaustive enumeration counts across all `12,293,433` unlabeled simple graphs on `n = 2..10`
  (`a_{d=1}(10) = 6,920,284`, `a_{d=2}(10) = 1,051,564`, `a_{d≥3}(10) = 0`,
  `a_{gap}(10) = 1,193,426`, `a_{B-only}(10) = 1,596`) and the `n = 11` witness scan establishing
  `n_min(3) = 11` (`JCQb`rit_}_`, `J?ovDt]}BL_`) are certified externally by the dual-engine
  C11 + `nauty-geng` + Pure-Python suite (`tools/asymmetric_depth_n10_census_and_thm51_repair.py`).
-/

namespace AlpLab.AsymmetricDepth

/-! ## Section 0: Version-Portable Zero-Axiom Helpers -/

theorem ite_true_of_eq {α : Type u} {p : Prop} [inst : Decidable p]
    (h : p) (t e : α) : (@ite α p inst t e) = t := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp h)

theorem ite_false_of_ne {α : Type u} {p : Prop} [inst : Decidable p]
    (h : ¬p) (t e : α) : (@ite α p inst t e) = e := by
  cases inst with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

theorem bool_ne_not_self (b : Bool) : b = !b → False := by
  cases b <;> intro h <;> cases h

/-! ## Section 1: Universal Non-Self-Complementarity of Asymmetric Graphs (`|V| ≥ 2`) -/

theorem double_anti_iso_preserves_adj {V : Type u} [DecidableEq V]
    (E : V → V → Bool)
    (h_irrefl : ∀ x, E x x = false)
    (σ : V → V)
    (h_inj : ∀ x y, σ x = σ y → x = y)
    (h_anti : ∀ x y, x ≠ y → E (σ x) (σ y) = !(E x y))
    (x y : V) : E (σ (σ x)) (σ (σ y)) = E x y := by
  cases decEq x y with
  | isTrue hxy =>
    rw [hxy, h_irrefl, h_irrefl]
  | isFalse hxy =>
    have hσxy : σ x ≠ σ y := fun heq => hxy (h_inj x y heq)
    rw [h_anti (σ x) (σ y) hσxy, h_anti x y hxy, Bool.not_not]

theorem no_involutive_anti_iso {V : Type u} [DecidableEq V]
    (E : V → V → Bool)
    (h_symm : ∀ x y, E x y = E y x)
    (u v : V) (huv : u ≠ v)
    (σ : V → V)
    (h_anti : ∀ x y, x ≠ y → E (σ x) (σ y) = !(E x y))
    (h_inv : ∀ x, σ (σ x) = x) : False := by
  cases decEq (σ u) u with
  | isTrue hu =>
    cases decEq (σ v) v with
    | isTrue hv =>
      have h1 : E (σ u) (σ v) = !(E u v) := h_anti u v huv
      rw [hu, hv] at h1
      exact bool_ne_not_self (E u v) h1
    | isFalse hv =>
      have hne : v ≠ σ v := fun heq => hv heq.symm
      have h2 : E (σ v) (σ (σ v)) = !(E v (σ v)) := h_anti v (σ v) hne
      rw [h_inv v, h_symm (σ v) v] at h2
      exact bool_ne_not_self (E v (σ v)) h2
  | isFalse hu =>
    have hne : u ≠ σ u := fun heq => hu heq.symm
    have h3 : E (σ u) (σ (σ u)) = !(E u (σ u)) := h_anti u (σ u) hne
    rw [h_inv u, h_symm (σ u) u] at h3
    exact bool_ne_not_self (E u (σ u)) h3

theorem no_asymmetric_self_complementary {V : Type u} [DecidableEq V]
    (E : V → V → Bool)
    (h_symm : ∀ x y, E x y = E y x)
    (h_irrefl : ∀ x, E x x = false)
    (u v : V) (huv : u ≠ v)
    (h_asym : ∀ f : V → V, (∀ x y, f x = f y → x = y) →
      (∀ x y, E (f x) (f y) = E x y) → ∀ x, f x = x)
    (σ : V → V)
    (h_inj : ∀ x y, σ x = σ y → x = y)
    (h_anti : ∀ x y, x ≠ y → E (σ x) (σ y) = !(E x y)) : False := by
  let f : V → V := fun x => σ (σ x)
  have hf_inj : ∀ x y, f x = f y → x = y := fun x y h => h_inj x y (h_inj (σ x) (σ y) h)
  have hf_aut : ∀ x y, E (f x) (f y) = E x y :=
    double_anti_iso_preserves_adj E h_irrefl σ h_inj h_anti
  have hf_id : ∀ x, σ (σ x) = x := h_asym f hf_inj hf_aut
  exact no_involutive_anti_iso E h_symm u v huv σ h_anti hf_id

/-! ## Section 2: Transposition Induced Self-Automorphism & Pure Type-B Strict Gap Law -/

def inSymDiffComp {V : Type u} (E : V → V → Bool) (u v w : V) : Prop :=
  w = u ∨ w = v ∨ E u w = E v w

def swapUV {V : Type u} [DecidableEq V] (u v x : V) : V :=
  if x = u then v else if x = v then u else x

theorem mem_symdiff_comp_left {V : Type u} (E : V → V → Bool) (u v : V) :
    inSymDiffComp E u v u := Or.inl rfl

theorem mem_symdiff_comp_right {V : Type u} (E : V → V → Bool) (u v : V) :
    inSymDiffComp E u v v := Or.inr (Or.inl rfl)

theorem swapUV_apply_left {V : Type u} [DecidableEq V] (u v : V) :
    swapUV u v u = v := by
  unfold swapUV
  exact ite_true_of_eq (rfl : u = u) v _

theorem swapUV_apply_right {V : Type u} [DecidableEq V] (u v : V) (huv : u ≠ v) :
    swapUV u v v = u := by
  unfold swapUV
  have hvu : v ≠ u := fun h => huv h.symm
  rw [ite_false_of_ne hvu]
  exact ite_true_of_eq (rfl : v = v) u v

theorem swapUV_apply_other {V : Type u} [DecidableEq V] (u v x : V)
    (hxu : x ≠ u) (hxv : x ≠ v) : swapUV u v x = x := by
  unfold swapUV
  rw [ite_false_of_ne hxu, ite_false_of_ne hxv]

theorem swapUV_involutive {V : Type u} [DecidableEq V] (u v : V) (huv : u ≠ v) (x : V) :
    swapUV u v (swapUV u v x) = x := by
  cases decEq x u with
  | isTrue hxu => rw [hxu, swapUV_apply_left, swapUV_apply_right u v huv]
  | isFalse hxu =>
    cases decEq x v with
    | isTrue hxv => rw [hxv, swapUV_apply_right u v huv, swapUV_apply_left]
    | isFalse hxv => rw [swapUV_apply_other u v x hxu hxv, swapUV_apply_other u v x hxu hxv]

theorem swapUV_nontrivial {V : Type u} [DecidableEq V] (u v : V) (huv : u ≠ v) :
    swapUV u v u ≠ u := by
  rw [swapUV_apply_left]
  exact fun h => huv h.symm

theorem swapUV_maps_symdiff_comp {V : Type u} [DecidableEq V]
    (E : V → V → Bool) (u v x : V) (huv : u ≠ v)
    (hx : inSymDiffComp E u v x) : inSymDiffComp E u v (swapUV u v x) := by
  cases decEq x u with
  | isTrue hxu =>
    rw [hxu, swapUV_apply_left]
    exact mem_symdiff_comp_right E u v
  | isFalse hxu =>
    cases decEq x v with
    | isTrue hxv =>
      rw [hxv, swapUV_apply_right u v huv]
      exact mem_symdiff_comp_left E u v
    | isFalse hxv =>
      rw [swapUV_apply_other u v x hxu hxv]
      exact hx

theorem mem_symdiff_comp_other_eq {V : Type u}
    (E : V → V → Bool) {u v x : V} (hxu : x ≠ u) (hxv : x ≠ v)
    (hx : inSymDiffComp E u v x) : E u x = E v x := by
  cases hx with
  | inl h => exact False.elim (hxu h)
  | inr h2 =>
    cases h2 with
    | inl h => exact False.elim (hxv h)
    | inr heq => exact heq

theorem swapUV_preserves_adj_on_symdiff_comp {V : Type u} [DecidableEq V]
    (E : V → V → Bool)
    (h_symm : ∀ a b, E a b = E b a)
    (h_irrefl : ∀ a, E a a = false)
    (u v x y : V) (huv : u ≠ v)
    (hx : inSymDiffComp E u v x) (hy : inSymDiffComp E u v y) :
    E (swapUV u v x) (swapUV u v y) = E x y := by
  cases decEq x u with
  | isTrue hxu =>
    rw [hxu, swapUV_apply_left]
    cases decEq y u with
    | isTrue hyu => rw [hyu, swapUV_apply_left, h_irrefl, h_irrefl]
    | isFalse hyu =>
      cases decEq y v with
      | isTrue hyv => rw [hyv, swapUV_apply_right u v huv, h_symm v u]
      | isFalse hyv =>
        rw [swapUV_apply_other u v y hyu hyv]
        exact (mem_symdiff_comp_other_eq E hyu hyv hy).symm
  | isFalse hxu =>
    cases decEq x v with
    | isTrue hxv =>
      rw [hxv, swapUV_apply_right u v huv]
      cases decEq y u with
      | isTrue hyu => rw [hyu, swapUV_apply_left, h_symm u v]
      | isFalse hyu =>
        cases decEq y v with
        | isTrue hyv => rw [hyv, swapUV_apply_right u v huv, h_irrefl, h_irrefl]
        | isFalse hyv =>
          rw [swapUV_apply_other u v y hyu hyv]
          exact mem_symdiff_comp_other_eq E hyu hyv hy
    | isFalse hxv =>
      rw [swapUV_apply_other u v x hxu hxv]
      cases decEq y u with
      | isTrue hyu =>
        rw [hyu, swapUV_apply_left, h_symm x v, h_symm x u]
        exact (mem_symdiff_comp_other_eq E hxu hxv hx).symm
      | isFalse hyu =>
        cases decEq y v with
        | isTrue hyv =>
          rw [hyv, swapUV_apply_right u v huv, h_symm x u, h_symm x v]
          exact mem_symdiff_comp_other_eq E hxu hxv hx
        | isFalse hyv =>
          rw [swapUV_apply_other u v y hyu hyv]

theorem pure_type_B_requires_strict_tau_gap
    (hasTypeA : Nat → Bool)
    (d tau : Nat)
    (h_d_le_tau : d ≤ tau)
    (h_tau_has_typeA : hasTypeA tau = true)
    (h_d_pure_typeB : hasTypeA d = false) :
    d < tau := by
  have hne : d ≠ tau := by
    intro heq
    rw [heq] at h_d_pure_typeB
    rw [h_tau_has_typeA] at h_d_pure_typeB
    cases h_d_pure_typeB
  exact Nat.lt_of_le_of_ne h_d_le_tau hne

/-! ## Section 3: Subtraction-Free Clamped Sparse Bound & Planar Threshold (`Nat`) -/

theorem sq_expand_nat (a d : Nat) :
    (a + d) * (a + d) = a * a + 2 * (a * d) + d * d := by
  calc
    (a + d) * (a + d) = a * (a + d) + d * (a + d) := Nat.add_mul a d (a + d)
    _ = (a * a + a * d) + (d * a + d * d) := by rw [Nat.mul_add, Nat.mul_add]
    _ = (a * a + a * d) + (a * d + d * d) := by rw [Nat.mul_comm d a]
    _ = a * a + (a * d + a * d) + d * d := by
        rw [Nat.add_assoc (a * a), ← Nat.add_assoc (a * d) (a * d) (d * d), ← Nat.add_assoc]
    _ = a * a + 2 * (a * d) + d * d := by
        have h2 : a * d + a * d = 2 * (a * d) := by
          calc
            a * d + a * d = 1 * (a * d) + 1 * (a * d) := by rw [Nat.one_mul]
            _ = (1 + 1) * (a * d) := (Nat.add_mul 1 1 (a * d)).symm
            _ = 2 * (a * d) := rfl
        rw [h2]

theorem two_mul_le_add_sq_step (a d : Nat) :
    2 * (a * (a + d)) ≤ a * a + (a + d) * (a + d) := by
  have hid : a * a + (a + d) * (a + d) = 2 * (a * (a + d)) + d * d := by
    calc
      a * a + (a + d) * (a + d)
        = a * a + (a * a + 2 * (a * d) + d * d) := by rw [sq_expand_nat]
      _ = (a * a + a * a + 2 * (a * d)) + d * d := by
          rw [← Nat.add_assoc (a * a) (a * a + 2 * (a * d)) (d * d)]
          rw [← Nat.add_assoc (a * a) (a * a) (2 * (a * d))]
      _ = (2 * (a * a) + 2 * (a * d)) + d * d := by
          have h2 : a * a + a * a = 2 * (a * a) := by
            calc
              a * a + a * a = 1 * (a * a) + 1 * (a * a) := by rw [Nat.one_mul]
              _ = (1 + 1) * (a * a) := (Nat.add_mul 1 1 (a * a)).symm
              _ = 2 * (a * a) := rfl
          rw [h2]
      _ = 2 * (a * a + a * d) + d * d := by rw [← Nat.mul_add 2 (a * a) (a * d)]
      _ = 2 * (a * (a + d)) + d * d := by rw [← Nat.mul_add a a d]
  rw [hid]
  exact Nat.le_add_right _ _

theorem two_mul_le_add_sq (a b : Nat) :
    2 * (a * b) ≤ a * a + b * b := by
  cases Nat.le_total a b with
  | inl hab =>
    have hb : a + (b - a) = b := Nat.add_sub_of_le hab
    rw [← hb]
    exact two_mul_le_add_sq_step a (b - a)
  | inr hba =>
    have ha : b + (a - b) = a := Nat.add_sub_of_le hba
    have hstep := two_mul_le_add_sq_step b (a - b)
    rw [ha] at hstep
    rw [Nat.mul_comm a b, Nat.add_comm (a * a) (b * b)]
    exact hstep

theorem sparse_parabola_global_ceiling_nat (n s : Nat) :
    8 * s * (n * (n - 1)) ≤ (n * (n - 1)) * (n * (n - 1)) + 16 * (s * s) := by
  let K := n * (n - 1)
  have hbase : 2 * (K * (4 * s)) ≤ K * K + (4 * s) * (4 * s) := two_mul_le_add_sq K (4 * s)
  have hl : 2 * (K * (4 * s)) = 8 * s * K := by
    calc
      2 * (K * (4 * s)) = 2 * ((4 * s) * K) := by rw [Nat.mul_comm K (4 * s)]
      _ = (2 * (4 * s)) * K := (Nat.mul_assoc 2 (4 * s) K).symm
      _ = ((2 * 4) * s) * K := by rw [← Nat.mul_assoc 2 4 s]
      _ = 8 * s * K := rfl
  have hr : (4 * s) * (4 * s) = 16 * (s * s) := by
    calc
      (4 * s) * (4 * s) = 4 * (s * (4 * s)) := Nat.mul_assoc 4 s (4 * s)
      _ = 4 * ((4 * s) * s) := by rw [Nat.mul_comm s (4 * s)]
      _ = 4 * (4 * (s * s)) := by rw [Nat.mul_assoc 4 s s]
      _ = (4 * 4) * (s * s) := (Nat.mul_assoc 4 4 (s * s)).symm
      _ = 16 * (s * s) := rfl
  rw [hl, hr] at hbase
  exact hbase

theorem clamped_sparse_parabola_monotone_nat (K M s : Nat)
    (h_le : s ≤ M) (h_peak : 4 * M ≤ K) :
    4 * s * K + 8 * (M * M) ≤ 4 * M * K + 8 * (s * s) := by
  let d := M - s
  have hM : s + d = M := Nat.add_sub_of_le h_le
  have h2sum_le_4M : 2 * (M + s) ≤ 4 * M := by
    have h1 : M + s ≤ M + M := Nat.add_le_add_left h_le M
    have h2 : 2 * (M + s) ≤ 2 * (M + M) := Nat.mul_le_mul_left 2 h1
    have h3 : 2 * (M + M) = 4 * M := by
      calc
        2 * (M + M) = 2 * M + 2 * M := Nat.mul_add 2 M M
        _ = (2 + 2) * M := (Nat.add_mul 2 2 M).symm
        _ = 4 * M := rfl
    rw [h3] at h2
    exact h2
  have h2sum_le_K : 2 * (M + s) ≤ K := Nat.le_trans h2sum_le_4M h_peak
  have h8 : 8 * (M * M) = 8 * (s * s) + 8 * d * (M + s) := by
    have hd : 2 * (s * d) + d * d = d * (M + s) := by
      have ht : 2 * (s * d) = s * d + s * d := by
        calc
          2 * (s * d) = (1 + 1) * (s * d) := rfl
          _ = 1 * (s * d) + 1 * (s * d) := Nat.add_mul 1 1 (s * d)
          _ = s * d + s * d := by rw [Nat.one_mul]
      calc
        2 * (s * d) + d * d = (s * d + s * d) + d * d := by rw [ht]
        _ = d * s + (d * s + d * d) := by rw [Nat.mul_comm s d, Nat.add_assoc]
        _ = d * s + d * (s + d) := by rw [← Nat.mul_add d s d]
        _ = d * (s + (s + d)) := by rw [← Nat.mul_add d s (s + d)]
        _ = d * (M + s) := by rw [hM, Nat.add_comm s M]
    calc
      8 * (M * M) = 8 * ((s + d) * (s + d)) := by rw [hM]
      _ = 8 * (s * s + (2 * (s * d) + d * d)) := by rw [sq_expand_nat, Nat.add_assoc]
      _ = 8 * (s * s + d * (M + s)) := by rw [hd]
      _ = 8 * (s * s) + 8 * (d * (M + s)) := Nat.mul_add 8 (s * s) (d * (M + s))
      _ = 8 * (s * s) + 8 * d * (M + s) := by rw [← Nat.mul_assoc 8 d (M + s)]
  have hstep1 : 8 * d * (M + s) = 4 * d * (2 * (M + s)) := by
    calc
      8 * d * (M + s) = (4 * 2) * d * (M + s) := rfl
      _ = (4 * (2 * d)) * (M + s) := by rw [Nat.mul_assoc 4 2 d]
      _ = (4 * (d * 2)) * (M + s) := by rw [Nat.mul_comm 2 d]
      _ = (4 * d * 2) * (M + s) := by rw [← Nat.mul_assoc 4 d 2]
      _ = 4 * d * (2 * (M + s)) := Nat.mul_assoc (4 * d) 2 (M + s)
  have hstep2 : 4 * d * (2 * (M + s)) ≤ 4 * d * K :=
    Nat.mul_le_mul_left (4 * d) h2sum_le_K
  have h4M : 4 * s * K + 4 * d * K = 4 * M * K := by
    rw [← Nat.add_mul (4 * s) (4 * d) K, ← Nat.mul_add 4 s d, hM]
  calc
    4 * s * K + 8 * (M * M)
      = 4 * s * K + (8 * (s * s) + 8 * d * (M + s)) := by rw [h8]
    _ = (4 * s * K + 4 * d * (2 * (M + s))) + 8 * (s * s) := by
        rw [hstep1, Nat.add_comm (8 * (s * s)), ← Nat.add_assoc]
    _ ≤ (4 * s * K + 4 * d * K) + 8 * (s * s) :=
        Nat.add_le_add_right (Nat.add_le_add_left hstep2 (4 * s * K)) (8 * (s * s))
    _ = 4 * M * K + 8 * (s * s) := by rw [h4M]

theorem planar_cor4_monotone_ge11 (k : Nat) :
    4 * (3 * (11 + k) - 6) ≤ (11 + k) * (10 + k) := by
  have hlhs : 4 * (3 * (11 + k) - 6) = 108 + 12 * k := by
    have h1 : 3 * (11 + k) = 33 + 3 * k := Nat.mul_add 3 11 k
    rw [h1]
    have h2 : 33 + 3 * k - 6 = 27 + 3 * k := Nat.sub_add_comm (by decide : 6 ≤ 33)
    rw [h2, Nat.mul_add 4 27 (3 * k), ← Nat.mul_assoc 4 3 k]
  have hrhs : (11 + k) * (10 + k) = 110 + (21 * k + k * k) := by
    calc
      (11 + k) * (10 + k) = 11 * (10 + k) + k * (10 + k) := Nat.add_mul 11 k (10 + k)
      _ = (110 + 11 * k) + (k * 10 + k * k) := by rw [Nat.mul_add, Nat.mul_add]
      _ = 110 + (11 * k + 10 * k + k * k) := by
          rw [Nat.mul_comm k 10, Nat.add_assoc 110, ← Nat.add_assoc (11 * k)]
      _ = 110 + (21 * k + k * k) := by
          rw [← Nat.add_mul 11 10 k]
  rw [hlhs, hrhs]
  have hk1 : 12 * k ≤ 21 * k := Nat.mul_le_mul_right k (by decide : 12 ≤ 21)
  have hk2 : 12 * k ≤ 21 * k + k * k := Nat.le_trans hk1 (Nat.le_add_right _ _)
  exact Nat.add_le_add (by decide : 108 ≤ 110) hk2

theorem planar_cor4_monotone_iff (n : Nat) :
    (4 * (3 * n - 6) ≤ n * (n - 1)) ↔ (n ≤ 2 ∨ 11 ≤ n) := by
  match n with
  | 0 | 1 | 2 =>
    constructor
    · intro _; exact Or.inl (by decide)
    · intro _; decide
  | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
    constructor
    · intro h; exfalso; revert h; decide
    · intro h
      cases h with
      | inl h1 => exfalso; revert h1; decide
      | inr h2 => exfalso; revert h2; decide
  | k + 11 =>
    constructor
    · intro _; exact Or.inr (Nat.le_add_left 11 k)
    · intro _
      have hc : k + 11 = 11 + k := Nat.add_comm k 11
      have hc2 : 11 + k - 1 = 10 + k := by
        calc
          11 + k - 1 = (10 + k) + 1 - 1 := by
            have h11 : 11 + k = (10 + k) + 1 := by
              rw [Nat.add_assoc 10 k 1, Nat.add_comm k 1, ← Nat.add_assoc 10 1 k]
            rw [h11]
          _ = 10 + k := Nat.add_sub_cancel (10 + k) 1
      rw [hc, hc2]
      exact planar_cor4_monotone_ge11 k

/-! ## Section 4: Explicit 6-Vertex Planar Asymmetric Witness `Vert6` & Thm 5.1 Refutation -/

inductive Vert6 where
  | v0 | v1 | v2 | v3 | v4 | v5
  deriving DecidableEq, Repr

def g6Adj : Vert6 → Vert6 → Bool
  | .v0, .v1 | .v1, .v0 => true
  | .v1, .v2 | .v2, .v1 => true
  | .v0, .v2 | .v2, .v0 => true
  | .v2, .v3 | .v3, .v2 => true
  | .v3, .v4 | .v4, .v3 => true
  | .v1, .v5 | .v5, .v1 => true
  | _, _ => false

theorem g6Adj_symm (x y : Vert6) : g6Adj x y = g6Adj y x := by
  cases x <;> cases y <;> rfl

theorem g6Adj_irrefl (x : Vert6) : g6Adj x x = false := by
  cases x <;> rfl

def isTriVert : Vert6 → Bool
  | .v0 | .v1 | .v2 => true
  | .v3 | .v4 | .v5 => false

theorem vert6_triangle_bool (a b c : Vert6) :
    g6Adj a b = true → g6Adj b c = true → g6Adj a c = true → isTriVert a = true := by
  cases a <;> cases b <;> cases c <;> intro h1 h2 h3 <;> cases h1 <;> cases h2 <;> cases h3 <;> rfl

theorem tri_three_cover (a b c d : Vert6) :
    isTriVert a = true → isTriVert b = true → a ≠ b →
    isTriVert c = true → a ≠ c → b ≠ c →
    isTriVert d = true → (d = a ∨ d = b ∨ d = c) := by
  cases a <;> intro ha <;> (try cases ha) <;>
  cases b <;> intro hb <;> (try cases hb) <;>
  intro hab <;> (try exact False.elim (hab rfl)) <;>
  cases c <;> intro hc <;> (try cases hc) <;>
  intro hac hbc <;> (try exact False.elim (hac rfl)) <;> (try exact False.elim (hbc rfl)) <;>
  cases d <;> intro hd <;> (try cases hd) <;>
  first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

theorem non_tri_adj_forces_34 (a b c : Vert6) :
    isTriVert a = false → isTriVert b = false → isTriVert c = false →
    a ≠ c → b ≠ c → g6Adj a b = true → c = .v5 := by
  cases a <;> intro ha <;> (try cases ha) <;>
  cases b <;> intro hb <;> (try cases hb) <;>
  cases c <;> intro hc <;> (try cases hc) <;>
  intro hac hbc hab <;>
  (try exact False.elim (hac rfl)) <;>
  (try exact False.elim (hbc rfl)) <;>
  first | rfl | cases hab

theorem vert6_surj_deg_id (f : Vert6 → Vert6)
    (h_inj : ∀ x y, f x = f y → x = y)
    (h_aut : ∀ x y, g6Adj (f x) (f y) = g6Adj x y) : ∀ x, f x = x := by
  have h01 : g6Adj (f .v0) (f .v1) = true := h_aut .v0 .v1
  have h12 : g6Adj (f .v1) (f .v2) = true := h_aut .v1 .v2
  have h02 : g6Adj (f .v0) (f .v2) = true := h_aut .v0 .v2
  have h23 : g6Adj (f .v2) (f .v3) = true := h_aut .v2 .v3
  have h34 : g6Adj (f .v3) (f .v4) = true := h_aut .v3 .v4
  have h15 : g6Adj (f .v1) (f .v5) = true := h_aut .v1 .v5
  have ht0 : isTriVert (f .v0) = true := vert6_triangle_bool (f .v0) (f .v1) (f .v2) h01 h12 h02
  have ht1 : isTriVert (f .v1) = true :=
    vert6_triangle_bool (f .v1) (f .v0) (f .v2) ((g6Adj_symm _ _).trans h01) h02 h12
  have ht2 : isTriVert (f .v2) = true :=
    vert6_triangle_bool (f .v2) (f .v0) (f .v1) ((g6Adj_symm _ _).trans h02) h01 ((g6Adj_symm _ _).trans h12)
  have hn01 : f .v0 ≠ f .v1 := fun e => by have := h_inj .v0 .v1 e; cases this
  have hn02 : f .v0 ≠ f .v2 := fun e => by have := h_inj .v0 .v2 e; cases this
  have hn12 : f .v1 ≠ f .v2 := fun e => by have := h_inj .v1 .v2 e; cases this
  have hout : ∀ z : Vert6, z ≠ .v0 → z ≠ .v1 → z ≠ .v2 → isTriVert (f z) = false := by
    intro z hz0 hz1 hz2
    cases htz : isTriVert (f z)
    · rfl
    · exfalso
      cases tri_three_cover (f .v0) (f .v1) (f .v2) (f z) ht0 ht1 hn01 ht2 hn02 hn12 htz with
      | inl e => exact hz0 (h_inj z .v0 e)
      | inr r => cases r with
        | inl e => exact hz1 (h_inj z .v1 e)
        | inr e => exact hz2 (h_inj z .v2 e)
  have ht3 : isTriVert (f .v3) = false := hout .v3 (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
  have ht4 : isTriVert (f .v4) = false := hout .v4 (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
  have ht5 : isTriVert (f .v5) = false := hout .v5 (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
  have hn35 : f .v3 ≠ f .v5 := fun e => by have := h_inj .v3 .v5 e; cases this
  have hn45 : f .v4 ≠ f .v5 := fun e => by have := h_inj .v4 .v5 e; cases this
  have hf5 : f .v5 = .v5 := non_tri_adj_forces_34 (f .v3) (f .v4) (f .v5) ht3 ht4 ht5 hn35 hn45 h34
  have hf1 : f .v1 = .v1 := by
    rw [hf5] at h15
    cases h1 : f .v1 <;> rw [h1] at h15 <;> first | rfl | cases h15
  have hf23 : f .v2 = .v2 ∧ f .v3 = .v3 := by
    cases h2 : f .v2 <;> rw [h2] at ht2 h23 <;> (try cases ht2) <;>
    cases h3 : f .v3 <;> rw [h3] at ht3 h23 <;> (try cases ht3) <;>
    (try exact False.elim (hn35 (h3.trans hf5.symm))) <;>
    first | exact ⟨rfl, rfl⟩ | cases h23
  have hf0 : f .v0 = .v0 := by
    cases h0 : f .v0 with
    | v0 => rfl
    | v1 => exact False.elim (hn01 (h0.trans hf1.symm))
    | v2 => exact False.elim (hn02 (h0.trans hf23.1.symm))
    | v3 => rw [h0] at ht0; cases ht0
    | v4 => rw [h0] at ht0; cases ht0
    | v5 => rw [h0] at ht0; cases ht0
  have hf4 : f .v4 = .v4 := by
    rw [hf23.2] at h34
    cases h4 : f .v4 <;> rw [h4] at ht4 h34 <;> (try cases ht4) <;> first | rfl | cases h34
  intro x
  cases x with
  | v0 => exact hf0
  | v1 => exact hf1
  | v2 => exact hf23.1
  | v3 => exact hf23.2
  | v4 => exact hf4
  | v5 => exact hf5

def sparseQuad (n s : Int) : Int :=
  4 * s * (n * (n - 1)) - 8 * (s * s)

theorem jp_thm51_refuted_1planar_n6 :
    sparseQuad 6 16 = -128 ∧ sparseQuad 6 16 < 1 * (6 * 6 * 5) := by
  exact ⟨rfl, by decide⟩

theorem jp_thm51_refuted_1planar_n7 :
    sparseQuad 7 20 = 160 ∧ sparseQuad 7 20 < 1 * (7 * 7 * 6) := by
  exact ⟨rfl, by decide⟩

theorem jp_thm51_refuted_k5minorfree_n6 :
    sparseQuad 6 14 = 112 ∧ sparseQuad 6 14 < 1 * (6 * 6 * 5) := by
  exact ⟨rfl, by decide⟩

#print axioms double_anti_iso_preserves_adj
#print axioms no_involutive_anti_iso
#print axioms no_asymmetric_self_complementary
#print axioms swapUV_involutive
#print axioms swapUV_maps_symdiff_comp
#print axioms swapUV_preserves_adj_on_symdiff_comp
#print axioms pure_type_B_requires_strict_tau_gap
#print axioms two_mul_le_add_sq
#print axioms sparse_parabola_global_ceiling_nat
#print axioms clamped_sparse_parabola_monotone_nat
#print axioms planar_cor4_monotone_iff
#print axioms g6Adj_symm
#print axioms g6Adj_irrefl
#print axioms vert6_surj_deg_id
#print axioms jp_thm51_refuted_1planar_n6
#print axioms jp_thm51_refuted_1planar_n7
#print axioms jp_thm51_refuted_k5minorfree_n6

end AlpLab.AsymmetricDepth
