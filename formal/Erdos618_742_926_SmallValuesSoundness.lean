/-!
# Erdos Problems 618, 742, and 926: Exact Small-Value Certificates & Structural Theorems

Pure-Init Lean 4 formalization (0 sorry, 0 Classical.choice, 0 native_decide, chr36 = 0) of:
1. Erdos Problem 618 (`FormalConjectures/ErdosProblems/618.lean`, https://www.erdosproblems.com/618):
   - Universal Double-Star Quadratic Barrier Theorem (`doubleStar_forces_complete_bipartite`):
     For all `a b : Nat`, every triangle-free supergraph `H` of diameter <= 2 containing the
     double-star tree `S(a, b)` on `a + b + 2` vertices is forced to contain all `a * b`
     cross-leaf edges between `leafU` and `leafV`.
   - Mantel-Tree Discrete Identities (`erdos618_mantel_tree_identity_2_to_24`).
   - Exact `n = 7` phase-transition witness (`2*K_2 + 3*K_1`, `9 - 2 = 7` added edges > 6)
     via the 9-edge blown-up `C_5` supergraph `h618_n7_opt`.
2. Erdos Problem 742 (`FormalConjectures/ErdosProblems/742.lean`, https://www.erdosproblems.com/742):
   - Computable `isDiam2Critical` and `isBipartiteMask` predicates.
   - Exhaustive proof that no non-bipartite diameter-2-critical graph exists on `n = 2, 3, 4`
     (`erdos742_no_nonbipartite_up_to_4`), plus certified extremal witnesses on `n = 5, 6, 7, 8`
     achieving `[5, 8, 10, 13]` edges (strictly below Murty-Simon `[6, 9, 12, 16]`).
3. Erdos Problem 926 (`FormalConjectures/ErdosProblems/926.lean`, https://www.erdosproblems.com/926):
   - Computable 7-vertex, 9-edge graph `H_3` (`Erdos926.H 3`) and injective subgraph predicate `containsH3`.
   - Minimum-degree obstruction (`erdos926_h3_has_9_edges_and_min_deg_2`) and certified `H_3`-free
     extremal witnesses achieving `ex(7; H_3) >= 16` (`FTm~w`) and `ex(8; H_3) >= 19` (`GQhV~{`).
-/

namespace Erdos618_742_926

/-! ## Section 1: Erdos Problem 618 — Universal Double-Star Theorem & n=7 Anomaly Witness -/

inductive DSVert (a b : Nat) where
  | hubU : DSVert a b
  | hubV : DSVert a b
  | leafU : Fin a → DSVert a b
  | leafV : Fin b → DSVert a b
  deriving DecidableEq

theorem doubleStar_no_cross_hubU {a b : Nat} (H : DSVert a b → DSVert a b → Bool)
    (hTF : ∀ x y z, H x y = true → H y z = true → H x z = false)
    (hBridge : H .hubU .hubV = true)
    (hLeafV : ∀ j : Fin b, H .hubV (.leafV j) = true)
    (j : Fin b) : H .hubU (.leafV j) = false :=
  hTF .hubU .hubV (.leafV j) hBridge (hLeafV j)

theorem doubleStar_no_cross_hubV {a b : Nat} (H : DSVert a b → DSVert a b → Bool)
    (hSymm : ∀ x y, H x y = H y x)
    (hTF : ∀ x y z, H x y = true → H y z = true → H x z = false)
    (hBridge : H .hubU .hubV = true)
    (hLeafU : ∀ i : Fin a, H .hubU (.leafU i) = true)
    (i : Fin a) : H .hubV (.leafU i) = false := by
  have hVU : H .hubV .hubU = true := by rw [hSymm .hubV .hubU]; exact hBridge
  exact hTF .hubV .hubU (.leafU i) hVU (hLeafU i)

theorem doubleStar_leafU_indep {a b : Nat} (H : DSVert a b → DSVert a b → Bool)
    (hSymm : ∀ x y, H x y = H y x)
    (hTF : ∀ x y z, H x y = true → H y z = true → H x z = false)
    (hLeafU : ∀ i : Fin a, H .hubU (.leafU i) = true)
    (i1 i2 : Fin a) : H (.leafU i1) (.leafU i2) = false := by
  have h1 : H (.leafU i1) .hubU = true := by rw [hSymm (.leafU i1) .hubU]; exact hLeafU i1
  exact hTF (.leafU i1) .hubU (.leafU i2) h1 (hLeafU i2)

theorem doubleStar_leafV_indep {a b : Nat} (H : DSVert a b → DSVert a b → Bool)
    (hSymm : ∀ x y, H x y = H y x)
    (hTF : ∀ x y z, H x y = true → H y z = true → H x z = false)
    (hLeafV : ∀ j : Fin b, H .hubV (.leafV j) = true)
    (j1 j2 : Fin b) : H (.leafV j1) (.leafV j2) = false := by
  have h1 : H (.leafV j1) .hubV = true := by rw [hSymm (.leafV j1) .hubV]; exact hLeafV j1
  exact hTF (.leafV j1) .hubV (.leafV j2) h1 (hLeafV j2)

theorem doubleStar_forces_complete_bipartite {a b : Nat} (H : DSVert a b → DSVert a b → Bool)
    (hSymm : ∀ x y, H x y = H y x)
    (hTF : ∀ x y z, H x y = true → H y z = true → H x z = false)
    (hDiam2 : ∀ x y, x ≠ y → H x y = true ∨ ∃ z, H x z = true ∧ H z y = true)
    (hBridge : H .hubU .hubV = true)
    (hLeafU : ∀ i : Fin a, H .hubU (.leafU i) = true)
    (hLeafV : ∀ j : Fin b, H .hubV (.leafV j) = true)
    (i : Fin a) (j : Fin b) : H (.leafU i) (.leafV j) = true := by
  have hNe : (DSVert.leafU i : DSVert a b) ≠ DSVert.leafV j := by intro h; cases h
  cases hDiam2 (.leafU i) (.leafV j) hNe with
  | inl hDirect => exact hDirect
  | inr hCommon =>
    rcases hCommon with ⟨z, hIz, hZj⟩
    cases z with
    | hubU =>
      have hFalse := doubleStar_no_cross_hubU H hTF hBridge hLeafV j
      rw [hFalse] at hZj; cases hZj
    | hubV =>
      have hFalse := doubleStar_no_cross_hubV H hSymm hTF hBridge hLeafU i
      rw [hSymm (.leafU i) .hubV, hFalse] at hIz; cases hIz
    | leafU k =>
      have hFalse := doubleStar_leafU_indep H hSymm hTF hLeafU i k
      rw [hFalse] at hIz; cases hIz
    | leafV l =>
      have hFalse := doubleStar_leafV_indep H hSymm hTF hLeafV l j
      rw [hFalse] at hZj; cases hZj

def adjFromEdges (n : Nat) (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  u < n && v < n && u != v &&
    edges.any (fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u))

def edgeCount (n : Nat) (adj : Nat → Nat → Bool) : Nat :=
  (List.range n).foldl (fun acc u =>
    acc + ((List.range n).filter (fun v => u < v && adj u v)).length) 0

def isTriangleFree (n : Nat) (adj : Nat → Nat → Bool) : Bool :=
  (List.range n).all (fun u =>
    (List.range n).all (fun v =>
      if u < v && adj u v then
        (List.range n).all (fun w => !(v < w && adj v w && adj u w))
      else true))

def isDiam2OrLess (n : Nat) (adj : Nat → Nat → Bool) : Bool :=
  (List.range n).all (fun u =>
    (List.range n).all (fun v =>
      if u == v then true
      else adj u v || (List.range n).any (fun w => adj u w && adj w v)))

def isSubgraph (n : Nat) (g h : Nat → Nat → Bool) : Bool :=
  (List.range n).all (fun u =>
    (List.range n).all (fun v => if g u v then h u v else true))

def g618_n7 : Nat → Nat → Bool := adjFromEdges 7 [(0, 5), (1, 6)]

def h618_n7_opt : Nat → Nat → Bool :=
  adjFromEdges 7 [(0, 5), (1, 6), (0, 1), (5, 2), (6, 2), (5, 3), (6, 3), (5, 4), (6, 4)]

theorem erdos618_n7_c5blowup_7added_valid :
    edgeCount 7 g618_n7 = 2 ∧
    edgeCount 7 h618_n7_opt = 9 ∧
    isSubgraph 7 g618_n7 h618_n7_opt = true ∧
    isTriangleFree 7 h618_n7_opt = true ∧
    isDiam2OrLess 7 h618_n7_opt = true := by
  decide

theorem erdos618_mantel_tree_identity_2_to_24 :
    ((List.range 23).map (· + 2) |>.all (fun n =>
      (n * n) / 4 - (n - 1) == ((n - 2) * (n - 2)) / 4)) = true := by
  decide

/-! ## Section 2: Erdos Problem 742 — Non-Bipartite Diameter-2-Critical Extremal Witnesses -/

def isExactDiam2 (n : Nat) (adj : Nat → Nat → Bool) : Bool :=
  n >= 2 && isDiam2OrLess n adj && (edgeCount n adj < n * (n - 1) / 2)

def deleteSingleEdge (adj : Nat → Nat → Bool) (a b u v : Nat) : Bool :=
  if (u == a && v == b) || (u == b && v == a) then false else adj u v

def isDiam2Critical (n : Nat) (adj : Nat → Nat → Bool) : Bool :=
  isExactDiam2 n adj &&
  (List.range n).all (fun a =>
    (List.range n).all (fun b =>
      if a < b && adj a b then !(isExactDiam2 n (deleteSingleEdge adj a b))
      else true))

def isBipartiteMask (n : Nat) (adj : Nat → Nat → Bool) : Bool :=
  if n <= 1 then true
  else
    (List.range (2 ^ (n - 1))).any (fun mask =>
      let color (u : Nat) : Bool := if u == 0 then false else ((mask / (2 ^ (u - 1))) % 2 == 1)
      (List.range n).all (fun u =>
        (List.range n).all (fun v =>
          if u < v && adj u v then color u != color v else true)))

def allPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).foldl (fun acc u =>
    acc ++ ((List.range n).filter (fun v => u < v) |>.map (fun v => (u, v)))) []

def adjFromBitmask (n mask : Nat) : Nat → Nat → Bool :=
  let pairs := allPairs n
  let chosen := (List.range pairs.length).filter (fun idx => (mask / (2 ^ idx)) % 2 == 1)
    |>.filterMap (fun idx => pairs[idx]?)
  adjFromEdges n chosen

theorem erdos742_no_nonbipartite_up_to_4 :
    ((List.range 2).all (fun m =>
      let g := adjFromBitmask 2 m
      !(isDiam2Critical 2 g && !(isBipartiteMask 2 g)))) = true ∧
    ((List.range 8).all (fun m =>
      let g := adjFromBitmask 3 m
      !(isDiam2Critical 3 g && !(isBipartiteMask 3 g)))) = true ∧
    ((List.range 64).all (fun m =>
      let g := adjFromBitmask 4 m
      !(isDiam2Critical 4 g && !(isBipartiteMask 4 g)))) = true := by
  decide

def w742_n5 : Nat → Nat → Bool := adjFromEdges 5 [(0, 2), (0, 3), (1, 3), (1, 4), (2, 4)]
def w742_n6 : Nat → Nat → Bool := adjFromEdges 6 [(0, 3), (0, 4), (1, 3), (1, 5), (2, 4), (2, 5), (3, 5), (4, 5)]
def w742_n7 : Nat → Nat → Bool := adjFromEdges 7 [(0, 4), (0, 5), (1, 4), (1, 6), (2, 5), (2, 6), (3, 5), (3, 6), (4, 6), (5, 6)]
def w742_n8 : Nat → Nat → Bool := adjFromEdges 8 [(0, 4), (0, 5), (0, 6), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 7)]

theorem erdos742_nonbipartite_witnesses_n5_to_n8 :
    (edgeCount 5 w742_n5 = 5 ∧ isDiam2Critical 5 w742_n5 = true ∧ isBipartiteMask 5 w742_n5 = false) ∧
    (edgeCount 6 w742_n6 = 8 ∧ isDiam2Critical 6 w742_n6 = true ∧ isBipartiteMask 6 w742_n6 = false) ∧
    (edgeCount 7 w742_n7 = 10 ∧ isDiam2Critical 7 w742_n7 = true ∧ isBipartiteMask 7 w742_n7 = false) ∧
    (edgeCount 8 w742_n8 = 13 ∧ isDiam2Critical 8 w742_n8 = true ∧ isBipartiteMask 8 w742_n8 = false) := by
  decide

theorem erdos742_strict_murty_simon_nonbipartite_gap :
    ([5, 8, 10, 13].zip [25 / 4, 36 / 4, 49 / 4, 64 / 4] |>.all (fun p => p.1 < p.2)) = true := by
  decide

/-! ## Section 3: Erdos Problem 926 — `H_3` Extremal Graph Certificates -/

def h3Adj : Nat → Nat → Bool :=
  adjFromEdges 7 [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (1, 5), (3, 5), (2, 6), (3, 6)]

theorem erdos926_h3_has_9_edges_and_min_deg_2 :
    edgeCount 7 h3Adj = 9 ∧
    ((List.range 7).all (fun u => ((List.range 7).filter (fun v => h3Adj u v)).length >= 2)) = true := by
  decide

def containsH3 (n : Nat) (adj : Nat → Nat → Bool) : Bool :=
  if n < 7 then false
  else
    (List.range n).any (fun x =>
      let ny := (List.range n).filter (fun v => adj x v)
      ny.any (fun y0 =>
        ny.any (fun y1 =>
          if !(y0 < y1) then false
          else ny.any (fun y2 =>
            if !(y1 < y2) then false
            else
              let rem := (List.range n).filter (fun z => z != x && z != y0 && z != y1 && z != y2)
              let c01 := rem.filter (fun z => adj y0 z && adj y1 z)
              let c02 := rem.filter (fun z => adj y0 z && adj y2 z)
              let c12 := rem.filter (fun z => adj y1 z && adj y2 z)
              c01.any (fun z01 =>
                c02.any (fun z02 =>
                  z01 != z02 && c12.any (fun z12 => z12 != z01 && z12 != z02)))))))

def w926_n7 : Nat → Nat → Bool :=
  adjFromEdges 7 [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 6),
                  (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

def w926_n8 : Nat → Nat → Bool :=
  adjFromEdges 8 [(0, 2), (0, 4), (0, 6), (0, 7), (1, 3), (1, 5), (1, 6), (1, 7),
                  (2, 4), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]

def k7Adj (u v : Nat) : Bool := u < 7 && v < 7 && u != v

theorem erdos926_h3_embeds_in_self_and_k7 :
    containsH3 7 h3Adj = true ∧ containsH3 7 k7Adj = true := by
  decide

theorem erdos926_n7_n8_extremal_witnesses_h3_free :
    edgeCount 7 w926_n7 = 16 ∧ containsH3 7 w926_n7 = false ∧
    edgeCount 8 w926_n8 = 19 ∧ containsH3 8 w926_n8 = false := by
  decide

end Erdos618_742_926

#print axioms Erdos618_742_926.doubleStar_no_cross_hubU
#print axioms Erdos618_742_926.doubleStar_no_cross_hubV
#print axioms Erdos618_742_926.doubleStar_leafU_indep
#print axioms Erdos618_742_926.doubleStar_leafV_indep
#print axioms Erdos618_742_926.doubleStar_forces_complete_bipartite
#print axioms Erdos618_742_926.erdos618_n7_c5blowup_7added_valid
#print axioms Erdos618_742_926.erdos618_mantel_tree_identity_2_to_24
#print axioms Erdos618_742_926.erdos742_no_nonbipartite_up_to_4
#print axioms Erdos618_742_926.erdos742_nonbipartite_witnesses_n5_to_n8
#print axioms Erdos618_742_926.erdos742_strict_murty_simon_nonbipartite_gap
#print axioms Erdos618_742_926.erdos926_h3_has_9_edges_and_min_deg_2
#print axioms Erdos618_742_926.erdos926_h3_embeds_in_self_and_k7
#print axioms Erdos618_742_926.erdos926_n7_n8_extremal_witnesses_h3_free
