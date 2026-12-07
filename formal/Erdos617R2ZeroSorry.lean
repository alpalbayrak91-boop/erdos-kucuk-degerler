import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Fintype.Prod
import Mathlib.Combinatorics.Pigeonhole

/-!
# Erdős Problem 617 (`erdos_617.variants.r2`)

Standalone Lean 4 + Mathlib proof of `Erdos617.erdos_617.variants.r2` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/617.lean`).

Proves unconditionally that for every prime `p` (infinitely many `r`), the affine plane
`V = ZMod p × ZMod p` (`|V| = p^2`) with edge coloring `s((x₁, y₁), (x₂, y₂)) ↦ (y₂ - y₁) * (x₂ - x₁)⁻¹`
(in `ZMod p ≃ Fin p`) has the property that every `(p + 1)`-subset `S ⊆ V` hits all `p` colors
(by pigeonhole on the `p` parallel lines `y - m * x = c` for each slope `m ∈ ZMod p`).
Does NOT prove `erdos_617`, `r_eq_3`, or `r_eq_4`.
Zero `sorry`, zero `admit`, zero `decide`, zero `native_decide`.
-/

namespace Erdos617

/--
Erdős and Gyárfás [ErGy99] showed this property fails for infinitely many `r` if we replace `r^2 + 1`
by `r^2`.
-/
theorem erdos_617.variants.r2 :
    {r : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = r^2 ∧
      ∃ (coloring : Sym2 V → Fin r),
        ∀ (S : Finset V), S.card = r + 1 →
          ∀ (k : Fin r), ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ coloring s(u, v) = k}.Infinite := by
  refine Nat.infinite_setOfPred_prime.mono fun p hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨ZMod p × ZMod p, inferInstance, inferInstance, ?_, ?_⟩
  · simp [Fintype.card_prod, ZMod.card, sq]
  · let slope : ZMod p × ZMod p → ZMod p × ZMod p → Fin p :=
      fun u v => ⟨((v.2 - u.2) * (v.1 - u.1)⁻¹).val, ZMod.val_lt _⟩
    have hsymm : ∀ u v : ZMod p × ZMod p, slope u v = slope v u := by
      intro u v
      apply Fin.ext
      dsimp only [slope]
      congr 1
      rw [← neg_sub v.2 u.2, ← neg_sub v.1 u.1, inv_neg, mul_neg, neg_mul, neg_neg]
    let coloring : Sym2 (ZMod p × ZMod p) → Fin p := Sym2.lift ⟨slope, hsymm⟩
    refine ⟨coloring, fun S hScard k => ?_⟩
    let m : ZMod p := (k.val : ZMod p)
    let f : ZMod p × ZMod p → ZMod p := fun w => w.2 - m * w.1
    have hlt : (Finset.univ : Finset (ZMod p)).card < S.card := by
      rw [Finset.card_univ, ZMod.card, hScard]
      exact Nat.lt_succ_self p
    obtain ⟨u, huS, v, hvS, huv, hfeq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := f) hlt (fun _ _ => Finset.mem_univ _)
    refine ⟨u, huS, v, hvS, huv, ?_⟩
    have hdiff : v.2 - u.2 = m * (v.1 - u.1) := by
      have h1 : u.2 - m * u.1 = v.2 - m * v.1 := hfeq
      have h2 : u.2 + m * v.1 = v.2 + m * u.1 := by
        have h1' : u.2 = v.2 - m * v.1 + m * u.1 := sub_eq_iff_eq_add.mp h1
        rw [h1', add_right_comm, sub_add_cancel]
      have h3 : v.2 - u.2 = m * v.1 - m * u.1 := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm (m * v.1) u.2, h2]
      rw [h3, mul_sub]
    have hdx_ne : v.1 - u.1 ≠ 0 := by
      intro h0
      have hx : v.1 = u.1 := sub_eq_zero.mp h0
      have hy : v.2 = u.2 := sub_eq_zero.mp (by rw [hdiff, h0, mul_zero])
      exact huv (Prod.ext hx.symm hy.symm)
    have hsl : (v.2 - u.2) * (v.1 - u.1)⁻¹ = m := by
      rw [hdiff, mul_assoc, mul_inv_cancel₀ hdx_ne, mul_one]
    apply Fin.ext
    change ((v.2 - u.2) * (v.1 - u.1)⁻¹).val = k.val
    rw [hsl]
    exact ZMod.val_natCast_of_lt k.isLt

end Erdos617
