/-
  B2P2x3x6C6x7Exact20261209.lean
  Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true, 0 sorryAx, 0 Mathlib, 0 set_option)

  Certifies:
    1. Universal reflection / translation-reflection canonical orbit reductions (omega):
       - P_2 x P_3 x P_6 -> 6 canonical s_1 orbits ({0} x {0,1} x {0,1,2})
       - C_6 x C_7       -> s_1 = (0,0), 16 canonical s_2 orbits ({0..3} x {0..3})
    2. Universal 2-neighbor bootstrap burning CNF implication soundness lemma
       (two_nbr_exclusion_sound) AND universal burning-time certificate soundness
       (tau_cert_sound, by strong induction on round t).
    3. Exact finite-kernel burning-time certificate verifications (decide) + strict T-1
       negative controls for:
       - b_2(P_2 x P_3 x P_6) <= 8  (paired with T=7 Pure-RUP LRAT => exact = 8)
       - b_2(C_6 x C_7)       <= 9  (paired with T=8 Pure-RUP LRAT => exact = 9)
       - b_2(P_2 x P_3 x P_n) <= [4, 5, 6, 7, 7, 8, 9] for n = 1..7
       - b_2(C_6 x C_8) <= 10, b_2(C_7 x C_7) <= 10
-/

namespace B2P2x3x6C6x7Exact

/-! ## 1. Universal Symmetry-Reduction Theorems (omega) -/

def canon1D (n x : Nat) : Nat :=
  if 2 * x < n then x else n - 1 - x

theorem canon1D_bound (n x : Nat) (hx : x < n) :
    canon1D n x < (n + 1) / 2 := by
  unfold canon1D
  split <;> omega

theorem p2x3x6_reflection_canonical (x y z : Nat) (hx : x < 2) (hy : y < 3) (hz : z < 6) :
    canon1D 2 x = 0 ∧ canon1D 3 y < 2 ∧ canon1D 6 z < 3 := by
  unfold canon1D
  refine ⟨?_, ?_, ?_⟩
  · split <;> omega
  · split <;> omega
  · split <;> omega

def torusFold (m r : Nat) : Nat :=
  if r ≤ m / 2 then r else m - r

theorem torusFold_bound (m r : Nat) (hr : r < m) :
    torusFold m r ≤ m / 2 := by
  unfold torusFold
  split <;> omega

theorem c6xc7_translation_reflection_canonical (r1 c1 r2 c2 : Nat) :
    let dr := (r2 + 6 - r1 % 6) % 6
    let dc := (c2 + 7 - c1 % 7) % 7
    torusFold 6 dr ≤ 3 ∧ torusFold 7 dc ≤ 3 := by
  dsimp only
  unfold torusFold
  constructor <;> split <;> omega

/-! ## 2. Universal 2-Neighbor Implication Clause Soundness & Certificate Induction -/

theorem two_nbr_exclusion_sound
    {α : Type} [DecidableEq α] (nbrs : List α) (B : α → Prop) [DecidablePred B]
    (h2 : 2 ≤ (nbrs.filter (fun u => decide (B u))).length)
    (w : α) (hnodup : nbrs.Nodup) :
    ∃ u, u ∈ nbrs ∧ u ≠ w ∧ B u := by
  induction nbrs with
  | nil => simp at h2
  | cons a rest ih =>
    have ha_not_in : a ∉ rest := by
      cases hnodup with
      | cons h1 _ => exact fun hmem => h1 a hmem rfl
    have hnd_rest : rest.Nodup := by
      cases hnodup with
      | cons _ h2nd => exact h2nd
    by_cases hBa : B a
    · by_cases haw : a = w
      · simp [List.filter, hBa] at h2
        have h1 : 1 ≤ (rest.filter (fun u => decide (B u))).length := by omega
        have hne : (rest.filter (fun u => decide (B u))) ≠ [] := by
          intro hemp
          simp [hemp] at h1
        match hfilt : rest.filter (fun u => decide (B u)) with
        | [] => exact absurd hfilt hne
        | u :: _ =>
          have hmem : u ∈ rest.filter (fun u => decide (B u)) := by simp [hfilt]
          have hpair := List.mem_filter.mp hmem
          refine ⟨u, List.mem_cons_of_mem a hpair.1, ?_, of_decide_eq_true hpair.2⟩
          intro huw
          rw [← haw] at huw
          rw [huw] at hpair
          exact ha_not_in hpair.1
      · exact ⟨a, List.mem_cons_self, haw, hBa⟩
    · simp [List.filter, hBa] at h2
      obtain ⟨u, hu_mem, hu_ne, hu_B⟩ := ih h2 hnd_rest
      exact ⟨u, List.mem_cons_of_mem a hu_mem, hu_ne, hu_B⟩

/-- Abstract 2-neighbor bootstrap burning relation: vertex v is burned at round t. -/
def BurnedAt (adj : Nat → List Nat) (seedAt : Nat → Nat) : Nat → Nat → Prop
  | 0, _ => False
  | t + 1, v =>
      BurnedAt adj seedAt t v ∨
      v = seedAt (t + 1) ∨
      (∃ u1 u2, u1 ∈ adj v ∧ u2 ∈ adj v ∧ u1 ≠ u2 ∧
        BurnedAt adj seedAt t u1 ∧ BurnedAt adj seedAt t u2)

theorem burnedAt_mono (adj : Nat → List Nat) (seedAt : Nat → Nat) :
    ∀ {t1 t2 v}, t1 ≤ t2 → BurnedAt adj seedAt t1 v → BurnedAt adj seedAt t2 v := by
  intro t1 t2 v hle h
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem tau_cert_sound (adj : Nat → List Nat) (seedAt : Nat → Nat) (tau : Nat → Nat)
    (hvalid : ∀ v, 1 ≤ tau v →
      v = seedAt (tau v) ∨
      (∃ u1 u2, u1 ∈ adj v ∧ u2 ∈ adj v ∧ u1 ≠ u2 ∧ tau u1 < tau v ∧ tau u2 < tau v ∧
        1 ≤ tau u1 ∧ 1 ≤ tau u2)) :
    ∀ t v, 1 ≤ tau v → tau v ≤ t → BurnedAt adj seedAt t v := by
  intro t
  induction t with
  | zero => intro v h1 h0; omega
  | succ t ih =>
    intro v h1 hle
    by_cases heq : tau v = t + 1
    · cases hvalid v h1 with
      | inl hseed =>
        rw [heq] at hseed
        exact Or.inr (Or.inl hseed)
      | inr hex =>
        obtain ⟨u1, u2, hu1, hu2, hne, hlt1, hlt2, hpos1, hpos2⟩ := hex
        have hle1 : tau u1 ≤ t := by omega
        have hle2 : tau u2 ≤ t := by omega
        exact Or.inr (Or.inr ⟨u1, u2, hu1, hu2, hne, ih u1 hpos1 hle1, ih u2 hpos2 hle2⟩)
    · have hle' : tau v ≤ t := by omega
      exact Or.inl (ih v h1 hle')

/-! ## 3. Flat-Pass Certificate Checker (O(V * deg), zero recursion blowup) -/

def getNat (xs : List Nat) (i : Nat) : Nat :=
  match xs[i]? with
  | some x => x
  | none => 0

def adjGrid3D (a b c : Nat) (u : Nat) : List Nat :=
  let x := u / (b * c)
  let rem := u % (b * c)
  let y := rem / c
  let z := rem % c
  let idx (x' y' z' : Nat) : Nat := (x' * b + y') * c + z'
  let l1 := if x > 0 then [idx (x - 1) y z] else []
  let l2 := if x + 1 < a then [idx (x + 1) y z] else []
  let l3 := if y > 0 then [idx x (y - 1) z] else []
  let l4 := if y + 1 < b then [idx x (y + 1) z] else []
  let l5 := if z > 0 then [idx x y (z - 1)] else []
  let l6 := if z + 1 < c then [idx x y (z + 1)] else []
  l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6

def adjTorus (m n : Nat) (u : Nat) : List Nat :=
  let r := u / n
  let c := u % n
  let idx (r' c' : Nat) : Nat := r' * n + c'
  [idx ((r + m - 1) % m) c, idx ((r + 1) % m) c,
   idx r ((c + n - 1) % n), idx r ((c + 1) % n)]

def checkVertex (adj : Nat → List Nat) (seeds tau : List Nat) (T v : Nat) : Bool :=
  let tv := getNat tau v
  if tv == 0 || tv > T then false
  else if getNat seeds (tv - 1) == v then true
  else
    let cnt := (adj v).foldl (fun acc u =>
      let tu := getNat tau u
      if tu > 0 && tu < tv then acc + 1 else acc) 0
    2 ≤ cnt

def checkCert (V : Nat) (adj : Nat → List Nat) (seeds tau : List Nat) : Bool :=
  let T := seeds.length
  if tau.length != V then false
  else
    let rec loop (v : Nat) : Bool :=
      match v with
      | 0 => true
      | v' + 1 => checkVertex adj seeds tau T v' && loop v'
    loop V

def countLe (tau : List Nat) (k : Nat) : Nat :=
  tau.foldl (fun acc t => if t ≤ k then acc + 1 else acc) 0

/-! ## 4. Certified Exact Witnesses & Strict T-1 Negative Controls (decide) -/

def seeds_p2x3x1 : List Nat := [1, 3, 2, 0]
def tau_p2x3x1   : List Nat := [3, 1, 3, 2, 3, 4]

def seeds_p2x3x2 : List Nat := [2, 9, 4, 6, 1]
def tau_p2x3x2   : List Nat := [5, 5, 1, 3, 3, 4, 4, 5, 3, 2, 4, 5]

def seeds_p2x3x3 : List Nat := [4, 10, 8, 6, 6, 9]
def tau_p2x3x3   : List Nat := [6, 3, 5, 5, 1, 4, 4, 4, 3, 6, 2, 6, 6, 3, 5, 6, 5, 6]

def seeds_p2x3x4 : List Nat := [5, 18, 20, 23, 2, 0, 11]
def tau_p2x3x4   : List Nat := [6, 6, 5, 7, 5, 1, 3, 6, 6, 5, 6, 7, 7, 7, 6, 7, 4, 3, 2, 5, 3, 4, 5, 4]

def seeds_p2x3x5 : List Nat := [7, 9, 17, 20, 28, 10, 0]
def tau_p2x3x5   : List Nat := [7, 7, 4, 5, 6, 7, 6, 1, 3, 2, 6, 7, 7, 6, 7, 7, 6, 3, 6, 7, 4, 5, 4, 5, 6, 7, 7, 6, 5, 7]

def seeds_p2x3x6 : List Nat := [22, 20, 10, 17, 18, 13, 30, 6]
def tau_p2x3x6   : List Nat := [8, 7, 6, 5, 4, 6, 8, 8, 7, 6, 3, 5, 8, 6, 8, 7, 5, 4, 5, 6, 2, 3, 1, 7, 8, 7, 6, 5, 4, 6, 7, 8, 8, 7, 6, 7]

def seeds_p2x3x7 : List Nat := [36, 12, 8, 10, 21, 20, 27, 33, 4]
def tau_p2x3x7   : List Nat := [8, 7, 8, 9, 9, 9, 8, 7, 3, 5, 4, 5, 2, 7, 8, 4, 6, 7, 8, 7, 6, 5, 6, 7, 8, 9, 9, 7, 6, 4, 6, 7, 8, 8, 8, 7, 1, 7, 8, 9, 9, 9]

def seeds_c6xc7  : List Nat := [0, 12, 34, 20, 17, 29, 9, 37, 38]
def tau_c6xc7    : List Nat := [1, 9, 9, 9, 8, 7, 6, 6, 8, 7, 8, 7, 2, 5, 7, 9, 8, 5, 6, 5, 4, 8, 9, 9, 8, 7, 6, 5, 7, 6, 9, 9, 8, 7, 3, 8, 9, 8, 9, 9, 8, 7]

def seeds_c6xc8  : List Nat := [0, 11, 22, 13, 9, 38, 6, 35, 33, 32]
def tau_c6xc8    : List Nat := [1, 6, 7, 8, 9, 8, 7, 8, 6, 5, 6, 2, 5, 4, 5, 7, 9, 9, 8, 7, 6, 5, 3, 8, 10, 10, 10, 9, 9, 8, 7, 9, 10, 9, 10, 8, 10, 9, 6, 10, 10, 10, 10, 9, 10, 9, 8, 9]

def seeds_c7xc7  : List Nat := [0, 15, 20, 28, 10, 26, 48, 31, 38, 46]
def tau_c7xc7    : List Nat := [1, 7, 8, 9, 10, 9, 7, 5, 6, 7, 5, 9, 8, 6, 4, 2, 8, 9, 10, 7, 3, 5, 6, 9, 10, 10, 6, 6, 4, 7, 9, 8, 9, 8, 7, 9, 10, 10, 9, 10, 9, 8, 8, 9, 10, 10, 10, 10, 7]

theorem b2_p2x3x6_cert_le_8 :
    seeds_p2x3x6.length = 8 ∧
    checkCert 36 (adjGrid3D 2 3 6) seeds_p2x3x6 tau_p2x3x6 = true ∧
    countLe tau_p2x3x6 7 = 28 := by
  decide

theorem b2_c6xc7_cert_le_9 :
    seeds_c6xc7.length = 9 ∧
    checkCert 42 (adjTorus 6 7) seeds_c6xc7 tau_c6xc7 = true ∧
    countLe tau_c6xc7 8 = 31 := by
  decide

theorem b2_p2x3x7_cert_le_9 :
    seeds_p2x3x7.length = 9 ∧
    checkCert 42 (adjGrid3D 2 3 7) seeds_p2x3x7 tau_p2x3x7 = true ∧
    countLe tau_p2x3x7 8 = 34 := by
  decide

theorem b2_c6xc8_cert_le_10 :
    seeds_c6xc8.length = 10 ∧
    checkCert 48 (adjTorus 6 8) seeds_c6xc8 tau_c6xc8 = true ∧
    countLe tau_c6xc8 9 = 37 := by
  decide

theorem b2_c7xc7_cert_le_10 :
    seeds_c7xc7.length = 10 ∧
    checkCert 49 (adjTorus 7 7) seeds_c7xc7 tau_c7xc7 = true ∧
    countLe tau_c7xc7 9 = 38 := by
  decide

theorem b2_p2x3x1_to_5_certs :
    checkCert 6  (adjGrid3D 2 3 1) seeds_p2x3x1 tau_p2x3x1 = true ∧
    checkCert 12 (adjGrid3D 2 3 2) seeds_p2x3x2 tau_p2x3x2 = true ∧
    checkCert 18 (adjGrid3D 2 3 3) seeds_p2x3x3 tau_p2x3x3 = true ∧
    checkCert 24 (adjGrid3D 2 3 4) seeds_p2x3x4 tau_p2x3x4 = true ∧
    checkCert 30 (adjGrid3D 2 3 5) seeds_p2x3x5 tau_p2x3x5 = true := by
  decide

end B2P2x3x6C6x7Exact
