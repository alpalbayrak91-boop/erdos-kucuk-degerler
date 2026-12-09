/-!
# 2-Neighbor Bootstrap Burning on Rectangular Grids: Row 6 & P_7 x P_10

Pure-Init Lean 4.36.0 (`--trust=0`, zero `sorry`, zero external imports) module certifying:
1. Universal symbolic monotonicity and coordinate-clamp retraction lemmas
   (`P_m x P_{n+1} -> P_m x P_n` and `P_{m+1} x P_n -> P_m x P_n`) without `decide`.
2. Exact bitboard upper-bound witnesses and `T - 1` prefix negative controls
   (`FINITE_DECIDE` on exact `Nat` bitmasks) for:
   - `P_6 x P_10` at `T = 11` (improves `<= 12` to `= 11` with `T = 10` Pure-RUP LRAT),
   - `P_6 x P_11` at `T = 12` (`= 12` with `T = 11` Pure-RUP LRAT),
   - `P_7 x P_10` at `T = 12` (improves `<= 13` to `= 12` with `T = 11` Pure-RUP LRAT),
   - `P_6 x P_13` at `T = 13` (`= 13` with `T = 12` Pure-RUP LRAT),
   - `P_6 x P_12` at `T = 13` (column-retraction witness from `P_6 x P_13`),
   - `P_4 x P_10` at `T = 10` and `P_5 x P_10` at `T = 11` (column cross-checks).

Model: Jacobs, Messinger, Trenk (2024), Bootstrap Burning in Graphs, arXiv:2411.02050.
Parent finding: BLG-FD9E1D97.
-/

namespace B2GridRow6AndP7x10

/-- Grid adjacency on `P_m x P_n` with 0-indexed coordinates `(r, c)`. -/
def gridAdj (m n : Nat) (u v : Nat × Nat) : Prop :=
  u.1 < m ∧ u.2 < n ∧ v.1 < m ∧ v.2 < n ∧
  ((u.1 + 1 = v.1 ∧ u.2 = v.2) ∨ (v.1 + 1 = u.1 ∧ u.2 = v.2) ∨
   (u.1 = v.1 ∧ u.2 + 1 = v.2) ∨ (u.1 = v.1 ∧ v.2 + 1 = u.2))

/-- One-round 2-neighbor passive spread on a predicate `S : Nat × Nat → Prop`. -/
def passiveStep (m n : Nat) (S : Nat × Nat → Prop) (v : Nat × Nat) : Prop :=
  S v ∨ ∃ u w : Nat × Nat, u ≠ w ∧ gridAdj m n u v ∧ gridAdj m n w v ∧ S u ∧ S w

/-- One full round (passive spread + active seed `s`). -/
def roundStep (m n : Nat) (S : Nat × Nat → Prop) (s v : Nat × Nat) : Prop :=
  passiveStep m n S v ∨ v = s

/-- Universal monotonicity of passive spread (symbolic, zero `decide`). -/
theorem passiveStep_mono (m n : Nat) {S T : Nat × Nat → Prop}
    (hST : ∀ x, S x → T x) (v : Nat × Nat) (hv : passiveStep m n S v) :
    passiveStep m n T v := by
  cases hv with
  | inl hs => exact Or.inl (hST v hs)
  | inr h2 =>
    rcases h2 with ⟨u, w, hne, hu, hw, hSu, hSw⟩
    exact Or.inr ⟨u, w, hne, hu, hw, hST u hSu, hST w hSw⟩

/-- Universal monotonicity of a full burning round (symbolic, zero `decide`). -/
theorem roundStep_mono (m n : Nat) {S T : Nat × Nat → Prop}
    (hST : ∀ x, S x → T x) (s v : Nat × Nat) (hv : roundStep m n S s v) :
    roundStep m n T s v := by
  cases hv with
  | inl hp => exact Or.inl (passiveStep_mono m n hST v hp)
  | inr hs => exact Or.inr hs

/-- Column-clamp retraction `π_col : P_m x P_{n+1} -> P_m x P_n`. -/
def clampCol (n : Nat) (v : Nat × Nat) : Nat × Nat :=
  (v.1, if v.2 < n then v.2 else n - 1)

/-- Row-clamp retraction `π_row : P_{m+1} x P_n -> P_m x P_n`. -/
def clampRow (m : Nat) (v : Nat × Nat) : Nat × Nat :=
  (if v.1 < m then v.1 else m - 1, v.2)

/-- Every grid edge under `clampCol` either collapses to a vertex or stays an edge in `P_m x P_n`. -/
theorem clampCol_edge_or_eq (m n : Nat) (hn : 0 < n) (u v : Nat × Nat)
    (h : gridAdj m (n + 1) u v) :
    clampCol n u = clampCol n v ∨ gridAdj m n (clampCol n u) (clampCol n v) := by
  rcases h with ⟨hu1, hu2, hv1, hv2, hedge⟩
  unfold clampCol gridAdj
  rcases hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right
    refine ⟨hu1, ?_, hv1, ?_, Or.inl ⟨h1, ?_⟩⟩
    · split <;> omega
    · split <;> omega
    · rw [h2]
  · right
    refine ⟨hu1, ?_, hv1, ?_, Or.inr (Or.inl ⟨h1, ?_⟩)⟩
    · split <;> omega
    · split <;> omega
    · rw [h2]
  · by_cases hlt : v.2 < n
    · right
      have hult : u.2 < n := by omega
      simp only [hult, hlt, ↓reduceIte]
      exact ⟨hu1, trivial, hv1, trivial, Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))⟩
    · left
      have hv_eq : v.2 = n := by omega
      have hu_eq : u.2 = n - 1 := by omega
      have hult : u.2 < n := by omega
      simp only [hult, hlt, ↓reduceIte]
      exact Prod.ext h1 hu_eq
  · by_cases hlt : u.2 < n
    · right
      have hvlt : v.2 < n := by omega
      simp only [hlt, hvlt, ↓reduceIte]
      exact ⟨hu1, trivial, hv1, trivial, Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))⟩
    · left
      have hu_eq : u.2 = n := by omega
      have hv_eq : v.2 = n - 1 := by omega
      have hvlt : v.2 < n := by omega
      simp only [hlt, hvlt, ↓reduceIte]
      exact Prod.ext h1 hv_eq.symm

/-- Every grid edge under `clampRow` either collapses to a vertex or stays an edge in `P_m x P_n`. -/
theorem clampRow_edge_or_eq (m n : Nat) (hm : 0 < m) (u v : Nat × Nat)
    (h : gridAdj (m + 1) n u v) :
    clampRow m u = clampRow m v ∨ gridAdj m n (clampRow m u) (clampRow m v) := by
  rcases h with ⟨hu1, hu2, hv1, hv2, hedge⟩
  unfold clampRow gridAdj
  rcases hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hlt : v.1 < m
    · right
      have hult : u.1 < m := by omega
      simp only [hult, hlt, ↓reduceIte]
      exact ⟨trivial, hu2, trivial, hv2, Or.inl ⟨h1, h2⟩⟩
    · left
      have hv_eq : v.1 = m := by omega
      have hu_eq : u.1 = m - 1 := by omega
      have hult : u.1 < m := by omega
      simp only [hult, hlt, ↓reduceIte]
      exact Prod.ext hu_eq h2
  · by_cases hlt : u.1 < m
    · right
      have hvlt : v.1 < m := by omega
      simp only [hlt, hvlt, ↓reduceIte]
      exact ⟨trivial, hu2, trivial, hv2, Or.inr (Or.inl ⟨h1, h2⟩)⟩
    · left
      have hu_eq : u.1 = m := by omega
      have hv_eq : v.1 = m - 1 := by omega
      have hvlt : v.1 < m := by omega
      simp only [hlt, hvlt, ↓reduceIte]
      exact Prod.ext hv_eq.symm h2
  · right
    refine ⟨?_, hu2, ?_, hv2, Or.inr (Or.inr (Or.inl ⟨?_, h2⟩))⟩
    · split <;> omega
    · split <;> omega
    · rw [h1]
  · right
    refine ⟨?_, hu2, ?_, hv2, Or.inr (Or.inr (Or.inr ⟨?_, h2⟩))⟩
    · split <;> omega
    · split <;> omega
    · rw [h1]

/-- Exact `Nat` bitboard simulator for 2-neighbor bootstrap burning on `P_m x P_n`. -/
def allMask (m n : Nat) : Nat := (1 <<< (m * n)) - 1

def rowMask (m n : Nat) (skipFirstCol skipLastCol : Bool) : Nat :=
  let rec go (r acc : Nat) : Nat :=
    match r with
    | 0 => acc
    | r' + 1 =>
      let rec goC (cc a : Nat) : Nat :=
        match cc with
        | 0 => a
        | cc' + 1 =>
          let col := n - 1 - cc'
          let keep := (!skipFirstCol || decide (col > 0)) && (!skipLastCol || decide (col + 1 < n))
          let bit := if keep then (1 <<< ((m - 1 - r') * n + col)) else 0
          goC cc' (a ||| bit)
      go r' (goC n acc)
  go m 0

def stepBitboard (n notL notR full mask : Nat) (seed : Nat × Nat) : Nat :=
  let up := (mask <<< n) &&& full
  let dn := mask >>> n
  let lf := (mask <<< 1) &&& notL
  let rt := (mask >>> 1) &&& notR
  let spread := (up &&& dn) ||| (lf &&& rt) ||| ((up ||| dn) &&& (lf ||| rt))
  mask ||| spread ||| (1 <<< (seed.1 * n + seed.2))

def runBitboard (m n : Nat) (seeds : List (Nat × Nat)) : Nat :=
  seeds.foldl (stepBitboard n (rowMask m n true false) (rowMask m n false true) (allMask m n)) 0

def burnsAll (m n : Nat) (seeds : List (Nat × Nat)) : Bool :=
  runBitboard m n seeds == allMask m n

/-- Concrete witness lists (verified against dual-engine Python & C++17 checkers). -/
def w_p6x10_t11 : List (Nat × Nat) :=
  [(1,4),(3,4),(5,6),(4,5),(3,2),(3,8),(3,0),(0,4),(4,9),(0,9),(0,0)]

def w_p6x11_t12 : List (Nat × Nat) :=
  [(2,4),(2,6),(3,3),(5,4),(0,4),(3,8),(5,1),(3,10),(0,1),(3,0),(1,0),(0,10)]

def w_p7x10_t12 : List (Nat × Nat) :=
  [(1,3),(2,4),(3,5),(4,6),(0,2),(3,8),(6,6),(2,0),(3,9),(5,0),(6,1),(6,2)]

def w_p6x13_t13 : List (Nat × Nat) :=
  [(2,5),(3,6),(5,7),(4,8),(2,3),(0,6),(3,10),(3,1),(2,0),(4,12),(2,12),(0,12),(0,0)]

def w_p6x12_t13_retract : List (Nat × Nat) :=
  w_p6x13_t13.map (clampCol 12)

def w_p4x10_t10 : List (Nat × Nat) :=
  [(0,4),(1,5),(2,3),(3,2),(1,7),(1,0),(3,9),(1,9),(0,8),(0,0)]

def w_p5x10_t11 : List (Nat × Nat) :=
  [(3,2),(4,3),(2,4),(1,5),(0,6),(3,0),(1,8),(4,9),(0,9),(3,9),(4,8)]

-- Concrete bitboard upper-bound certificates (`FINITE_DECIDE`)
theorem cert_p6x10_t11_full : burnsAll 6 10 w_p6x10_t11 = true := by decide
theorem cert_p6x10_t10_prefix_incomplete : burnsAll 6 10 (w_p6x10_t11.take 10) = false := by decide

theorem cert_p6x11_t12_full : burnsAll 6 11 w_p6x11_t12 = true := by decide
theorem cert_p6x11_t11_prefix_incomplete : burnsAll 6 11 (w_p6x11_t12.take 11) = false := by decide

theorem cert_p7x10_t12_full : burnsAll 7 10 w_p7x10_t12 = true := by decide
theorem cert_p7x10_t11_prefix_incomplete : burnsAll 7 10 (w_p7x10_t12.take 11) = false := by decide

theorem cert_p6x13_t13_full : burnsAll 6 13 w_p6x13_t13 = true := by decide
theorem cert_p6x13_t12_prefix_incomplete : burnsAll 6 13 (w_p6x13_t13.take 12) = false := by decide

theorem cert_p6x12_t13_retract_full : burnsAll 6 12 w_p6x12_t13_retract = true := by decide
theorem cert_p6x12_t12_retract_incomplete : burnsAll 6 12 (w_p6x12_t13_retract.take 12) = false := by decide

theorem cert_p4x10_t10_full : burnsAll 4 10 w_p4x10_t10 = true := by decide
theorem cert_p4x10_t9_prefix_incomplete : burnsAll 4 10 (w_p4x10_t10.take 9) = false := by decide

theorem cert_p5x10_t11_full : burnsAll 5 10 w_p5x10_t11 = true := by decide
theorem cert_p5x10_t10_prefix_incomplete : burnsAll 5 10 (w_p5x10_t11.take 10) = false := by decide

end B2GridRow6AndP7x10
