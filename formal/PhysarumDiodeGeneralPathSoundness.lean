/-!
  AlpLab KONU-10 (IS-KESIF-01 Generalization): Arbitrary-Length Finite Path
  Diode-Directed Physarum Lyapunov Telescope Inequality.
  Pure-Init Lean 4.36.0 | --trust=0 -DwarningAsError=true | 0 sorry | 0 chr(36).
-/

namespace AlpLab.PhysarumDiodeGeneral

def posPart (x : Int) : Int := if 0 ≤ x then x else 0

theorem le_posPart (x : Int) : x ≤ posPart x := by
  unfold posPart
  split <;> omega

theorem posPart_nonneg (x : Int) : 0 ≤ posPart x := by
  unfold posPart
  split <;> omega

theorem posPart_zero_of_nonpos {x : Int} (hx : x ≤ 0) : posPart x = 0 := by
  unfold posPart
  split <;> omega

theorem posPart_mono {x y : Int} (h : x ≤ y) : posPart x ≤ posPart y := by
  unfold posPart
  split <;> split <;> omega

/-- Sum of diode-rectified potential drops along an arbitrary finite path
    starting at `p0` and visiting `rest` in order. -/
def diodeDropSum : Int → List Int → Int
  | _, [] => 0
  | p, q :: qs => posPart (p - q) + diodeDropSum q qs

/-- Last vertex potential along a non-empty path `(p :: rest)`. -/
def pathEnd : Int → List Int → Int
  | p, [] => p
  | _, q :: qs => pathEnd q qs

theorem diodeDropSum_nonneg : ∀ (p : Int) (ps : List Int), 0 ≤ diodeDropSum p ps
  | _, [] => by simp [diodeDropSum]
  | p, q :: qs => by
    simp only [diodeDropSum]
    have h1 := posPart_nonneg (p - q)
    have h2 := diodeDropSum_nonneg q qs
    omega

/-- Arbitrary-length BMV diode Lyapunov telescope theorem:
    for ANY finite directed path `p0 -> p1 -> ... -> pk`,
    `p0 - pk <= sum_{i=0}^{k-1} max(p_i - p_{i+1}, 0)`. -/
theorem diode_lyapunov_telescope_general : ∀ (p : Int) (ps : List Int),
    p - pathEnd p ps ≤ diodeDropSum p ps
  | p, [] => by simp [pathEnd, diodeDropSum]
  | p, q :: qs => by
    simp only [pathEnd, diodeDropSum]
    have hstep : p - q ≤ posPart (p - q) := le_posPart (p - q)
    have ih : q - pathEnd q qs ≤ diodeDropSum q qs := diode_lyapunov_telescope_general q qs
    omega

/-- Specialization recovering the 3-edge path inequality. -/
theorem diode_lyapunov_telescope_3 (p0 p1 p2 p3 : Int) :
    p0 - p3 ≤ posPart (p0 - p1) + posPart (p1 - p2) + posPart (p2 - p3) := by
  have h := diode_lyapunov_telescope_general p0 [p1, p2, p3]
  simp only [pathEnd, diodeDropSum] at h
  omega

end AlpLab.PhysarumDiodeGeneral
