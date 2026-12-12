module

public import Mathlib.Data.Nat.Totient

/-!
# Erdos Problem 418 — Browkin-Schinzel (1995) Non-Cototient Family

Upstream target: `google-deepmind/formal-conjectures`
File: `FormalConjectures/ErdosProblems/418.lean`
Blob SHA: `edb3d933dfe8f8d39133db2872fef76674632b8a`
-/

@[expose] public section

namespace Erdos418

theorem erdos_418.variants.soln :
    { 2 ^ (k + 1) * 509203 | k } ⊆ { (n - n.totient : ℕ) | n }ᶜ := by
  sorry

end Erdos418

end
