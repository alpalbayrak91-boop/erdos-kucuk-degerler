-- Pure-Init Lean 4.36.0: Universal 3D Grid 2-Neighbor Bootstrap Burning Retraction Monotonicity
-- and O(1) SWAR Certified Finite Witnesses (P_2xP_2xP_11..14, P_3xP_3xP_6..8, P_4xP_4xP_4).
-- Zero Mathlib, zero set_option, zero sorryAx, zero ASCII-36 bytes.

namespace B2Grid3D

structure Pt where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr

def inGrid (a b c : Nat) (p : Pt) : Prop :=
  p.x < a ∧ p.y < b ∧ p.z < c

def adj1 (u v : Nat) : Prop :=
  u + 1 = v ∨ v + 1 = u

def adj (p q : Pt) : Prop :=
  (adj1 p.x q.x ∧ p.y = q.y ∧ p.z = q.z) ∨
  (p.x = q.x ∧ adj1 p.y q.y ∧ p.z = q.z) ∨
  (p.x = q.x ∧ p.y = q.y ∧ adj1 p.z q.z)

theorem adj1_symm {u v : Nat} (h : adj1 u v) : adj1 v u := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem adj_symm {p q : Pt} (h : adj p q) : adj q p := by
  rcases h with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · exact Or.inl ⟨adj1_symm hx, hy.symm, hz.symm⟩
  · exact Or.inr (Or.inl ⟨hx.symm, adj1_symm hy, hz.symm⟩)
  · exact Or.inr (Or.inr ⟨hx.symm, hy.symm, adj1_symm hz⟩)

theorem adj_parity {p q : Pt} (h : adj p q) :
    (p.x + p.y + p.z) % 2 ≠ (q.x + q.y + q.z) % 2 := by
  rcases h with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · rcases hx with hx | hx <;> omega
  · rcases hy with hy | hy <;> omega
  · rcases hz with hz | hz <;> omega

theorem grid3d_triangle_free {p q r : Pt} (h1 : adj p q) (h2 : adj q r) (h3 : adj p r) : False := by
  have hpq := adj_parity h1
  have hqr := adj_parity h2
  have hpr := adj_parity h3
  omega

def clampZ (c : Nat) (p : Pt) : Pt :=
  ⟨p.x, p.y, if p.z < c then p.z else c - 1⟩

theorem clampZ_inGrid {a b c : Nat} (hc : 0 < c) {p : Pt} (hp : inGrid a b (c + 1) p) :
    inGrid a b c (clampZ c p) := by
  rcases hp with ⟨hx, hy, hz⟩
  unfold inGrid clampZ
  refine ⟨hx, hy, ?_⟩
  by_cases h : p.z < c
  · simp [h]
  · simp [h]; omega

theorem clampZ_adj_or_eq {c : Nat} (hc : 0 < c) {p q : Pt}
    (hp : p.z < c + 1) (hq : q.z < c + 1) (h : adj p q) :
    clampZ c p = clampZ c q ∨ adj (clampZ c p) (clampZ c q) := by
  unfold clampZ
  rcases h with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · right; left
    refine ⟨hx, hy, ?_⟩
    rw [hz]
  · right; right; left
    refine ⟨hx, hy, ?_⟩
    rw [hz]
  · by_cases hpc : p.z < c <;> by_cases hqc : q.z < c
    · right; right; right
      simp [hpc, hqc, hx, hy, hz]
    · left
      simp [hpc, hqc, hx, hy]
      rcases hz with hz | hz <;> omega
    · left
      simp [hpc, hqc, hx, hy]
      rcases hz with hz | hz <;> omega
    · left
      simp [hpc, hqc, hx, hy]

theorem clampZ_fiber_adj {c : Nat} (hc : 0 < c) {w1 w2 : Pt}
    (h1 : w1.z < c + 1) (h2 : w2.z < c + 1)
    (hne : w1 ≠ w2) (hpi : clampZ c w1 = clampZ c w2) : adj w1 w2 := by
  have hx : w1.x = w2.x := by simpa [clampZ] using congrArg Pt.x hpi
  have hy : w1.y = w2.y := by simpa [clampZ] using congrArg Pt.y hpi
  have hz_eq : (if w1.z < c then w1.z else c - 1) = (if w2.z < c then w2.z else c - 1) := by
    simpa [clampZ] using congrArg Pt.z hpi
  have hzne : w1.z ≠ w2.z := by
    intro hzeq
    apply hne
    cases w1; cases w2; simp_all
  right; right
  refine ⟨hx, hy, ?_⟩
  unfold adj1
  by_cases hc1 : w1.z < c <;> by_cases hc2 : w2.z < c
  · simp [hc1, hc2] at hz_eq; exact absurd hz_eq hzne
  · simp [hc1, hc2] at hz_eq; left; omega
  · simp [hc1, hc2] at hz_eq; right; omega
  · omega

theorem clampZ_fiber_no_common_neighbor {c : Nat} (hc : 0 < c) {u w1 w2 : Pt}
    (h1 : w1.z < c + 1) (h2 : w2.z < c + 1)
    (hne : w1 ≠ w2) (hpi : clampZ c w1 = clampZ c w2)
    (ha1 : adj u w1) (ha2 : adj u w2) : False := by
  have hw := clampZ_fiber_adj hc h1 h2 hne hpi
  exact grid3d_triangle_free ha1 hw ha2

inductive Burned (a b c : Nat) (src : Nat → Pt) : Nat → Pt → Prop where
  | source (t : Nat) (h : inGrid a b c (src t)) :
      Burned a b c src (t + 1) (src t)
  | persist (t : Nat) (u : Pt) (hb : Burned a b c src t u) :
      Burned a b c src (t + 1) u
  | percolate (t : Nat) (u w1 w2 : Pt)
      (hu : inGrid a b c u)
      (h1 : Burned a b c src t w1)
      (h2 : Burned a b c src t w2)
      (hne : w1 ≠ w2)
      (ha1 : adj u w1)
      (ha2 : adj u w2) :
      Burned a b c src (t + 1) u

theorem burned_inGrid {a b c : Nat} {src : Nat → Pt} {t : Nat} {u : Pt}
    (hb : Burned a b c src t u) : inGrid a b c u := by
  induction hb with
  | source _ h => exact h
  | persist _ _ _ ih => exact ih
  | percolate _ _ _ _ hu _ _ _ _ _ => exact hu

theorem burn2_retraction_subset {a b c : Nat} (hc : 0 < c) (src : Nat → Pt)
    {t : Nat} {u : Pt} (hb : Burned a b (c + 1) src t u) :
    Burned a b c (fun k => clampZ c (src k)) t (clampZ c u) := by
  induction hb with
  | source k h =>
      exact Burned.source k (clampZ_inGrid hc h)
  | persist k u _ ih =>
      exact Burned.persist k (clampZ c u) ih
  | percolate k u w1 w2 hu hb1 hb2 hne ha1 ha2 ih1 ih2 =>
      have hw1 := burned_inGrid hb1
      have hw2 := burned_inGrid hb2
      have hpu := clampZ_inGrid hc hu
      rcases clampZ_adj_or_eq hc hu.2.2 hw1.2.2 ha1 with heq1 | hadj1
      · rw [heq1]; exact Burned.persist k (clampZ c w1) ih1
      · rcases clampZ_adj_or_eq hc hu.2.2 hw2.2.2 ha2 with heq2 | hadj2
        · rw [heq2]; exact Burned.persist k (clampZ c w2) ih2
        · have hpine : clampZ c w1 ≠ clampZ c w2 := by
            intro hpi
            exact clampZ_fiber_no_common_neighbor hc hw1.2.2 hw2.2.2 hne hpi ha1 ha2
          exact Burned.percolate k (clampZ c u) (clampZ c w1) (clampZ c w2)
            hpu ih1 ih2 hpine hadj1 hadj2

theorem b2_grid3d_monotone_z {a b c T : Nat} (hc : 0 < c) (src : Nat → Pt)
    (hall : ∀ u, inGrid a b (c + 1) u → Burned a b (c + 1) src T u) :
    ∀ v, inGrid a b c v → Burned a b c (fun k => clampZ c (src k)) T v := by
  intro v hv
  have hv_ext : inGrid a b (c + 1) v := ⟨hv.1, hv.2.1, Nat.lt_succ_of_lt hv.2.2⟩
  have hcv : clampZ c v = v := by
    cases v with
    | mk x y z =>
      unfold clampZ
      simp [hv.2.2]
  rw [← hcv]
  exact burn2_retraction_subset hc src (hall v hv_ext)

-- O(1) 6-shift SWAR bitmask verifier (zero per-vertex loops per round)
def vid (b c x y z : Nat) : Nat := (x * b + y) * c + z

def repeatBlock (block width count : Nat) : Nat :=
  match count with
  | 0 => 0
  | k + 1 => block ||| (repeatBlock block width k <<< width)

def swarStep (b c allM mNotZLast mNotZFirst mNotYLast mNotYFirst : Nat)
    (m src : Nat) : Nat :=
  let n1 := (m >>> 1) &&& mNotZLast
  let n2 := (m <<< 1) &&& mNotZFirst
  let n3 := (m >>> c) &&& mNotYLast
  let n4 := (m <<< c) &&& mNotYFirst
  let n5 := (m >>> (b * c)) &&& allM
  let n6 := (m <<< (b * c)) &&& allM
  let s1 := n1 ^^^ n2; let c1 := n1 &&& n2
  let s2 := n3 ^^^ n4; let c2 := n3 &&& n4
  let s3 := n5 ^^^ n6; let c3 := n5 &&& n6
  let ge2 := c1 ||| c2 ||| c3 ||| (s1 &&& s2) ||| (s1 &&& s3) ||| (s2 &&& s3)
  (m ||| (1 <<< src) ||| ge2) &&& allM

def runBurnSWAR (a b c : Nat) (srcs : List (Nat × Nat × Nat)) : Bool :=
  let n := a * b * c
  let allM := (1 <<< n) - 1
  let zLastBlock := (1 <<< (c - 1)) - 1
  let mNotZLast := repeatBlock zLastBlock c (a * b)
  let zFirstBlock := ((1 <<< (c - 1)) - 1) <<< 1
  let mNotZFirst := repeatBlock zFirstBlock c (a * b)
  let yLastBlock := (1 <<< ((b - 1) * c)) - 1
  let mNotYLast := repeatBlock yLastBlock (b * c) a
  let yFirstBlock := ((1 <<< ((b - 1) * c)) - 1) <<< c
  let mNotYFirst := repeatBlock yFirstBlock (b * c) a
  let finalM := srcs.foldl
    (fun m p => swarStep b c allM mNotZLast mNotZFirst mNotYLast mNotYFirst m (vid b c p.1 p.2.1 p.2.2)) 0
  finalM == allM

theorem witness_P2xP2xP11_le_10 :
    runBurnSWAR 2 2 11 [(0,0,4),(0,1,5),(0,1,7),(1,1,8),(0,0,2),(0,0,10),(1,0,1),(1,1,0),(1,1,10),(0,0,8)] = true := by
  decide

theorem witness_P2xP2xP12_le_10 :
    runBurnSWAR 2 2 12 [(0,0,4),(1,1,6),(1,1,4),(1,1,2),(1,1,8),(1,1,0),(1,0,10),(0,1,10),(1,0,11),(0,1,11)] = true := by
  decide

theorem witness_P2xP2xP13_le_11 :
    runBurnSWAR 2 2 13 [(0,0,4),(0,1,3),(1,1,10),(0,1,9),(0,0,8),(1,1,2),(0,1,12),(0,0,6),(0,0,0),(1,1,0),(1,1,6)] = true := by
  decide

theorem witness_P2xP2xP14_le_12 :
    runBurnSWAR 2 2 14 [(0,0,5),(0,0,7),(0,1,8),(0,0,2),(1,0,3),(1,0,9),(0,0,0),(0,0,13),(1,1,11),(0,0,11),(1,1,13),(1,1,0)] = true := by
  decide

theorem witness_P3xP3xP6_le_9 :
    runBurnSWAR 3 3 6 [(1,1,2),(1,2,3),(1,2,0),(0,0,3),(2,0,4),(2,0,1),(1,1,5),(0,2,5),(2,2,5)] = true := by
  decide

theorem witness_P3xP3xP7_le_9 :
    runBurnSWAR 3 3 7 [(1,1,3),(1,0,2),(0,2,3),(2,1,4),(1,1,0),(1,1,5),(1,1,6),(2,1,6),(2,0,0)] = true := by
  decide

theorem witness_P3xP3xP8_le_10 :
    runBurnSWAR 3 3 8 [(0,1,2),(1,2,3),(1,1,4),(1,0,5),(2,1,1),(1,0,7),(1,0,0),(2,2,6),(2,1,7),(0,2,7)] = true := by
  decide

theorem witness_P4xP4xP4_le_9 :
    runBurnSWAR 4 4 4 [(1,1,1),(2,2,2),(2,3,1),(3,3,3),(0,1,0),(2,0,1),(3,1,0),(0,0,3),(0,3,3)] = true := by
  decide

#print axioms b2_grid3d_monotone_z
#print axioms witness_P2xP2xP12_le_10
#print axioms witness_P4xP4xP4_le_9

end B2Grid3D
