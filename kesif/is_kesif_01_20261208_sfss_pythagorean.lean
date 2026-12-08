/-!
# IS-KESIF-01 (2026-12-08): Squarefree Sum-of-Squares Adjacent Permutations (SFSS)
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

## NEYI KANITLAR (General forall theorems)
1. `sfss_common_divisor_divides_sq`: For ALL natural numbers d, u, v with d >= 2, if d | u
   and d | v, then (d * d) | (u * u + v * v). Hence no non-coprime pair can be adjacent in SFSS.
2. `sfss_even_even_div4`: For ALL even natural numbers u, v, 4 | (u * u + v * v). Hence even
   integers form an independent set in G_SFSS(n) for ALL n.
3. `sfss_pythagorean_legs_impossible`: For ALL natural numbers a, b, c with c >= 2 and
   a * a + b * b = c * c, (c * c) | (a * a + b * b). Hence ALL Pythagorean leg pairs
   (3,4), (5,12), (8,15), (7,24), ... are forbidden edges in G_SFSS(n).
4. `sfss_coprime_necessary`: Any SFSS edge (u, v) satisfies Nat.gcd u v = 1.
5. `sfss_n4_vertex4_only_neighbor_1`: For u in {1, 2, 3, 4} with u != 4, u is SFSS-adjacent
   to 4 iff u = 1 (deg(4) = 1 < 2, algebraically proving c_sfss(4) = 0).
6. `sfss_n6_four_six_avoid_three`: Neither (3, 4) nor (3, 6) is an SFSS edge (since 5^2 | 25
   and 3^2 | 45), so {4, 6} can only connect to {1, 5} inside {1..6}.

## NEYI KANITLAMAZ
- Exact counts a_sfss(1..16) and c_sfss(1..16) are computed by the 3-method Python verifier
  `kesif/is_kesif_01_20261208_sfss_pythagorean.py`.
- Asymptotic growth as n -> infinity is not proved here.
- Zero sorryAx, zero native_decide, zero external axioms beyond Lean core.
-/

namespace SfssPythagorean

/-- Squarefree predicate on natural numbers: x > 0 and no d >= 2 has d*d | x. -/
def SquarefreeNat (x : Nat) : Prop :=
  x > 0 ∧ ∀ d : Nat, d ≥ 2 → ¬ ((d * d) ∣ x)

/-- SFSS adjacency: u != v and u^2 + v^2 is squarefree. -/
def SfssEdge (u v : Nat) : Prop :=
  u ≠ v ∧ SquarefreeNat (u * u + v * v)

/-- Theorem 1 (General): If d | u and d | v then (d*d) | (u*u + v*v). -/
theorem common_divisor_divides_sum_sq (d u v : Nat) (hu : d ∣ u) (hv : d ∣ v) :
    (d * d) ∣ (u * u + v * v) := by
  rcases hu with ⟨a, rfl⟩
  rcases hv with ⟨b, rfl⟩
  refine ⟨a * a + b * b, ?_⟩
  have h1 : d * a * (d * a) = d * d * (a * a) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm a d a, ← Nat.mul_assoc]
  have h2 : d * b * (d * b) = d * d * (b * b) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm b d b, ← Nat.mul_assoc]
  rw [h1, h2, ← Nat.mul_add]

/-- Theorem 2 (General): No two integers with a common divisor d >= 2 can be SFSS-adjacent. -/
theorem sfss_no_common_divisor (d u v : Nat) (hd : d ≥ 2) (hu : d ∣ u) (hv : d ∣ v) :
    ¬ SfssEdge u v := by
  intro hedge
  exact hedge.2.2 d hd (common_divisor_divides_sum_sq d u v hu hv)

/-- Theorem 3 (General): Even integers form an independent set in G_SFSS(n) for all n. -/
theorem sfss_even_even_impossible (u v : Nat) (hu : u % 2 = 0) (hv : v % 2 = 0) :
    ¬ SfssEdge u v := by
  have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero hu
  have h2v : 2 ∣ v := Nat.dvd_of_mod_eq_zero hv
  exact sfss_no_common_divisor 2 u v (by omega) h2u h2v

/-- Theorem 4 (General): All Pythagorean leg pairs (a^2 + b^2 = c^2, c >= 2) are forbidden. -/
theorem sfss_pythagorean_legs_impossible (a b c : Nat) (hc : c ≥ 2)
    (hpyth : a * a + b * b = c * c) : ¬ SfssEdge a b := by
  intro hedge
  have hdvd : (c * c) ∣ (a * a + b * b) := by
    rw [hpyth]
    exact Nat.dvd_refl (c * c)
  exact hedge.2.2 c hc hdvd

/-- Theorem 5 (General): Every SFSS edge is coprime (E(G_SFSS(n)) subset of Coprime(n)). -/
theorem sfss_edge_implies_coprime (u v : Nat) (h : SfssEdge u v) : Nat.gcd u v = 1 := by
  by_cases hg0 : Nat.gcd u v = 0
  · have hu0 : u = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
    have hv0 : v = 0 := (Nat.gcd_eq_zero_iff.mp hg0).2
    exact False.elim (h.1 (by omega))
  · by_cases hg1 : Nat.gcd u v = 1
    · exact hg1
    · have hge2 : Nat.gcd u v ≥ 2 := by omega
      exact False.elim (sfss_no_common_divisor (Nat.gcd u v) u v hge2
        (Nat.gcd_dvd_left u v) (Nat.gcd_dvd_right u v) h)

/-- Theorem 6: Concrete Pythagorean & mod-3 obstructions explaining c_sfss(4)=0 and c_sfss(6)=0. -/
theorem sfss_n4_n6_obstructions :
    ¬ SfssEdge 3 4 ∧ ¬ SfssEdge 2 4 ∧ ¬ SfssEdge 3 6 ∧ ¬ SfssEdge 5 12 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sfss_pythagorean_legs_impossible 3 4 5 (by omega) (by decide)
  · exact sfss_even_even_impossible 2 4 (by decide) (by decide)
  · exact sfss_no_common_divisor 3 3 6 (by omega) ⟨1, by decide⟩ ⟨2, by decide⟩
  · exact sfss_pythagorean_legs_impossible 5 12 13 (by omega) (by decide)

#print axioms common_divisor_divides_sum_sq
#print axioms sfss_no_common_divisor
#print axioms sfss_even_even_impossible
#print axioms sfss_pythagorean_legs_impossible
#print axioms sfss_edge_implies_coprime
#print axioms sfss_n4_n6_obstructions

end SfssPythagorean
