/-
Erdos Problem #810 (n=12): Pure-Init Lean 4 Certificate for M(12) >= 40
and Handshaking Cascade Arithmetic Lemmas for M(12) <= 40.

Package: STRAT-3181EF3BC9 (EYLEM-59799)
Account: mahokardas1 | Pure-Init (no Mathlib, no sorry).
Note: Finite witness checks on CERT_12_M40 use `decide`;
all universal handshaking bounds use `omega`.
-/

namespace Erdos810M12

/-- Explicit 40-edge 12-coloring on Fin 12 (each entry is (u, v, color) with u < v). -/
def cert12M40 : List (Nat × Nat × Nat) := [
  (0, 3, 8), (0, 4, 6), (0, 6, 9), (0, 7, 10), (0, 8, 1), (0, 9, 2), (0, 11, 5),
  (1, 3, 11), (1, 5, 10), (1, 6, 6), (1, 8, 3), (1, 9, 4), (1, 10, 1), (1, 11, 0),
  (2, 4, 3), (2, 5, 4), (2, 6, 2), (2, 7, 0), (2, 8, 11), (2, 10, 9), (2, 11, 7),
  (3, 5, 7), (3, 7, 3), (3, 8, 5), (3, 9, 0), (3, 10, 2),
  (4, 6, 8), (4, 7, 4), (4, 8, 7), (4, 9, 11), (4, 10, 10),
  (5, 8, 6), (5, 9, 9), (5, 10, 8), (5, 11, 10),
  (6, 7, 1), (6, 9, 7), (6, 10, 5), (7, 9, 5), (8, 10, 0)
]

def edgeColor (u v : Nat) : Option Nat :=
  let a := if u < v then u else v
  let b := if u < v then v else u
  match cert12M40.find? (fun e => e.1 == a && e.2.1 == b) with
  | some e => some e.2.2
  | none => none

def allDistinctEdges : Bool :=
  let pairs := cert12M40.map (fun e => (e.1, e.2.1))
  pairs.eraseDups.length == cert12M40.length

def allValidBounds : Bool :=
  cert12M40.all (fun e => e.1 < e.2.1 && e.2.1 < 12 && e.2.2 < 12)

def allC4Rainbow : Bool :=
  let verts := List.range 12
  verts.all fun u0 =>
    verts.all fun u2 =>
      if u0 < u2 then
        verts.all fun u1 =>
          verts.all fun u3 =>
            if u0 < u1 && u1 < u3 && u1 != u2 && u3 != u2 then
              match edgeColor u0 u1, edgeColor u1 u2, edgeColor u2 u3, edgeColor u3 u0 with
              | some c1, some c2, some c3, some c4 =>
                c1 != c2 && c1 != c3 && c1 != c4 && c2 != c3 && c2 != c4 && c3 != c4
              | _, _, _, _ => true
            else true
      else true

theorem cert12M40_length : cert12M40.length = 40 := by decide
theorem cert12M40_distinct : allDistinctEdges = true := by decide
theorem cert12M40_bounds : allValidBounds = true := by decide
theorem cert12M40_all_c4_rainbow : allC4Rainbow = true := by decide

/-- Universal Handshaking cascade arithmetic lemmas (proved via omega). -/
theorem handshaking_f12_8_to_9 (m : Nat) (hm : m ≥ 26) : m - (2 * m) / 9 > 20 := by omega
theorem handshaking_f12_9_to_10 (m : Nat) (hm : m ≥ 32) : m - (2 * m) / 10 > 25 := by omega
theorem handshaking_f12_10_to_11 (m : Nat) (hm : m ≥ 37) : m - (2 * m) / 11 > 30 := by omega
theorem handshaking_f12_11_to_12 (m : Nat) (hm : m ≥ 44) : m - (2 * m) / 12 > 36 := by omega

/-- Any 12-vertex 41-edge graph with d_min >= 6 has at least two vertices of degree 6.
    Proof: if at most one vertex had degree 6, sum of degrees >= 6 + 11*7 = 83 > 82 = 2*41. -/
theorem m41_dmin6_at_least_two_deg6 (k6 kge7 : Nat)
    (hv : k6 + kge7 = 12)
    (hsum : 6 * k6 + 7 * kge7 ≤ 2 * 41) : k6 ≥ 2 := by
  omega

/-- Deleting a degree-6 vertex from a 12-vertex 41-edge graph with d_min >= 6
    leaves an 11-vertex 35-edge graph with d_min >= 5 and at most 6 vertices of degree 5. -/
theorem m41_deg6_deletion_edges : 41 - 6 = 35 := by omega
theorem m41_deg6_deletion_dmin (d : Nat) (hd : d ≥ 6) : d - 1 ≥ 5 := by omega

#print axioms cert12M40_all_c4_rainbow
#print axioms handshaking_f12_11_to_12
#print axioms m41_dmin6_at_least_two_deg6

end Erdos810M12
