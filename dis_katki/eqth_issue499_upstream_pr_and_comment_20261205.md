# Upstream PR Patch & Issue Comment Draft for `teorth/equational_theories#499`

- **Target Issue:** [teorth/equational_theories#499](https://github.com/teorth/equational_theories/issues/499) ("METATHEOREM: remove the use of choice in Completeness")
- **Target File:** [equational_theories/Completeness.lean](https://github.com/teorth/equational_theories/blob/main/equational_theories/Completeness.lean) (blob SHA `06908b723c0b2ec23033aeed051296dacaf752ba`, 9008 B)
- **Verified Companion Modules:**
  - `formal/EquationalTheoriesIssue499ExactAxiomBoundary.lean` (from `BLG-88CAE573` / commit `8f8ae82da616`)
  - `formal/EquationalTheoriesIssue499UpstreamPatch.lean` (general `[DecidableEq α]` choice-free completeness + choice-free `evalHom.map_op'` and `Quot.liftEq`)

## 1. Exact Mathematical Answer to Issue #499

1. **Why `PhiAsSubst_aux` cannot be made choice-free for arbitrary `α` without `[DecidableEq α]`:**
   In `EquationalTheoriesIssue499ExactAxiomBoundary.lean`, we prove constructively (using only `[propext, Quot.sound]`, zero `Classical.choice`) that even the 2-point lifting principle without `[DecidableEq α]` implies full Law of Excluded Middle (`∀ P : Prop, P ∨ ¬ P`), and `PhiAsSubst_aux` implies a global section of `Quotient.mk` on `FreeMagmaWithLaws`.
2. **Complete choice-free fix for `[DecidableEq α]` (including `α = Nat`, which indexes all 4,694 laws in `equational_theories`):**
   Every `MagmaLaw α` mentions only finitely many variables (`E.lhs.toList ++ E.rhs.toList`). By induction on this finite list using only `Quotient.exists_rep` (which eliminates into `Prop` via `Quot.ind`, with zero `Classical.choice`), we construct a syntactic substitution `σ : α → FreeMagma β` agreeing with `φ` on all variables of `E` (`liftOnList_of_decidableEq`). This eliminates `Classical.choice` from `FreeMagmaWithLaws.isModel`, `Completeness'`, and `Completeness` for any `[DecidableEq α]` (and any `β : Type v`, even uncountable).
3. **Immediate choice-free cleanup in `evalHom` and `Quot.liftEq` (for all `α, β`):**
   The `-- hmpf choice again.` proof in `FreeMagmaWithLaws.evalHom.map_op'` and the `Quotient.exists_rep` proof in `Quot.liftEq` are replaced by 1-line `Quotient.inductionOn₂` and `Quotient.inductionOn` proofs with zero `Classical.choice`.

## 2. Proposed Minimal Diff Against `equational_theories/Completeness.lean`

```diff
--- a/equational_theories/Completeness.lean
+++ b/equational_theories/Completeness.lean
@@ -100,19 +100,45 @@ theorem FreeMagmaWithLaws.isDerives {α β} {Γ : Ctx α} {E : MagmaLaw β} :
   repeat rw [evalInMagma_leaf] at h'
   exact h'
 
--- Sadly, we falter here and use choice. Somewhat confident it's not needed.
-theorem PhiAsSubst_aux {α β γ} (Γ : Ctx α) (φ : β → FreeMagmaWithLaws γ Γ) :
-    ∃ (σ : β → FreeMagma γ), ∀ x, φ x = embed Γ (σ x) := by
-  refine Classical.axiomOfChoice (r := λ x y ↦ φ x = (embed Γ) y) fun x ↦ ?_
-  have ⟨a, h⟩ := (Quotient.exists_rep (φ x))
-  exact ⟨a, h.symm⟩
-
-theorem PhiAsSubst {α β γ} (Γ : Ctx α) (φ : β → FreeMagmaWithLaws γ Γ) :
-  ∃ (σ : β → FreeMagma γ), φ = (embed Γ) ∘ σ := by
-  have ⟨σ, h⟩ := PhiAsSubst_aux Γ φ
-  exact ⟨σ, funext fun _ ↦ h _⟩
-
-theorem FreeMagmaWithLaws.isModel {α} (β) (Γ : Ctx α) : FreeMagmaWithLaws β Γ ⊧ Γ := by
+private def FreeMagma.first {α} : FreeMagma α → α
+  | .Leaf a => a
+  | .Fork l _ => l.first
+
+private def FreeMagma.toList {α} : FreeMagma α → List α
+  | .Leaf a => [a]
+  | .Fork l r => l.toList ++ r.toList
+
+private theorem evalInMagma_congr_on_list {α G} [Magma G]
+    (t : FreeMagma α) (f g : α → G) (h : ∀ x, x ∈ t.toList → f x = g x) :
+    t ⬝ f = t ⬝ g := by
+  induction t with
+  | Leaf a => exact h a (List.mem_singleton_self a)
+  | Fork l r ihl ihr =>
+    simp only [evalInMagma]
+    rw [ihl (fun x hx => h x (List.mem_append_left _ hx)),
+        ihr (fun x hx => h x (List.mem_append_right _ hx))]
+
+theorem liftOnList_of_decidableEq {α β γ} [DecidableEq β]
+    (Γ : Ctx α) (φ : β → FreeMagmaWithLaws γ Γ) (t₀ : FreeMagma γ) :
+    ∀ (L : List β), ∃ σ : β → FreeMagma γ, ∀ x, x ∈ L → φ x = embed Γ (σ x)
+  | [] => ⟨fun _ => t₀, fun _ h => nomatch h⟩
+  | a :: rest => by
+    have ⟨σ', hσ'⟩ := liftOnList_of_decidableEq Γ φ t₀ rest
+    have ⟨ta, hta⟩ := Quotient.exists_rep (φ a)
+    refine ⟨fun x => if x = a then ta else σ' x, fun x hx => ?_⟩
+    by_cases hxa : x = a
+    · subst hxa; simp; exact hta.symm
+    · simp [hxa]
+      cases hx with
+      | head => exact absurd rfl hxa
+      | tail _ hmem => exact hσ' x hmem
+
+theorem FreeMagmaWithLaws.isModel {α} [DecidableEq α] (β) (Γ : Ctx α) : FreeMagmaWithLaws β Γ ⊧ Γ := by
   intro E mem φ
   simp only [satisfiesPhi]
-  have ⟨σ, eq_sig⟩ := (PhiAsSubst _ φ)
-  rw [eq_sig]
+  have ⟨t₀, _⟩ := Quotient.exists_rep (φ E.lhs.first)
+  have ⟨σ, hσ⟩ := liftOnList_of_decidableEq Γ φ t₀ (E.lhs.toList ++ E.rhs.toList)
+  have hlhs : E.lhs ⬝ φ = E.lhs ⬝ (embed Γ ∘ σ) :=
+    evalInMagma_congr_on_list E.lhs φ (embed Γ ∘ σ) (fun x hx => hσ x (List.mem_append_left _ hx))
+  have hrhs : E.rhs ⬝ φ = E.rhs ⬝ (embed Γ ∘ σ) :=
+    evalInMagma_congr_on_list E.rhs φ (embed Γ ∘ σ) (fun x hx => hσ x (List.mem_append_right _ hx))
+  rw [hlhs, hrhs]
   repeat rw [FreeMagmaWithLaws.evalInMagmaIsQuot]
   exact Quotient.sound ⟨derive'.SubstAx mem _⟩
@@ -182,12 +208,8 @@ def FreeMagmaWithLaws.evalHom {α β G} {Γ : Ctx α}
   toFun := FreeMagmaWithLaws.eval φ modelsG
   map_op' := by
     simp only [eval, Magma.op, ForkWithLaws, embed]
     intro x y
-    -- hmpf choice again.
-    have ⟨ x_bar, eqx ⟩ := Quotient.exists_rep x
-    have ⟨ y_bar, eqy ⟩ := Quotient.exists_rep y
-    rw [← eqx, ← eqy, Quotient.lift₂_mk]
-    repeat rw [Quotient.lift_mk]
-    simp [evalInMagma]
+    exact Quotient.inductionOn₂ x y (fun _ _ => rfl)
 
@@ -201,10 +223,7 @@ lemma eq_app : ∀ α β (f g : α → β), f = g → ∀ x, f x = g x := fun _ _ _ _ a x ↦ congrFun a x
 
--- FIXME: does this exist in mathlib?
 lemma Quot.liftEq {α β} [s : Setoid α] (f g : Quotient s → β) (h : f ∘ (⟦.⟧) = g ∘ (⟦.⟧)) :
     f = g := by
-  refine funext fun x => ?_
-  let ⟨ x_bar, eq_x ⟩ := Quotient.exists_rep x
-  exact eq_x ▸ congrFun h x_bar
+  exact funext fun q => Quotient.inductionOn q (fun a => congrFun h a)
```

## 3. Ready-to-Post Issue #499 Comment (with AI Disclosure)

> We analyzed the exact axiom boundary for removing `Classical.choice` from `equational_theories/Completeness.lean` (Issue #499):
>
> 1. **Exact boundary (why `[DecidableEq α]` is necessary for `PhiAsSubst`-style lifting):** Without `[DecidableEq α]`, even the 2-variable lifting lemma (`∃ σ, φ a = embed Γ (σ a) ∧ φ b = embed Γ (σ b)`) constructively implies full `LEM` (`∀ P : Prop, P ∨ ¬ P`), via `Γ_P := { E | P ∧ E = (Lf true ≃ Lf false) }`. Formalized in Lean 4 with `#print axioms` showing only `[propext, Quot.sound]`.
> 2. **Choice-free `isModel`, `Completeness'`, and `Completeness` for any `[DecidableEq α]` (including `α = Nat`):** Since every `MagmaLaw α` mentions only finitely many variables (`E.lhs.toList ++ E.rhs.toList`), finite-list induction using `Quotient.exists_rep` (`Quot.ind`) builds a syntactic substitution `σ` agreeing with `φ` on `E` without `Classical.choice`. Note that in `models_def'`, removing `classical` / `models_toNat` is also required if one wants the universe-polymorphic `Completeness'` to remain choice-free; for `α, β : Type` (covering `MagmaLaw Nat`), `FreeMagmaWithLaws β Γ : Type` directly avoids `models_def'`.
> 3. **Unconditional choice-free `evalHom.map_op'` and `Quot.liftEq`:** Both can be simplified to 1-line `Quotient.inductionOn₂` / `Quotient.inductionOn` proofs with zero `Classical.choice`.
>
> *(AI disclosure: Lean formalization and axiom audit were developed and machine-checked with AI assistance using Lean 4.36.0 `--trust=0 -DwarningAsError=true`.)*
