/-!
# Erdős Problem #103 — Finite Decidable `A_2` Eisenstein Lattice Variant (`h_hex`)

- **Target:** `FormalConjectures/ErdosProblems/103.lean` & Standalone Lean 4 Kernel Verification
- **Package:** `EYLEM-1372-12010950` | **Topic:** `KONU-4-ONCU-ARGE-VITRIN`
- **Proof-Method Disclosure:**
  1. **Universal Symbolic Theorems (proved for all `p, q, t ∈ ℤ × ℤ`, no `decide`):**
     - Quadratic completions `4 * loeschianNorm (u, v) = 3 * u^2 + (2 * v - u)^2` and
       `4 * loeschianNorm (u, v) = 3 * v^2 + (2 * u - v)^2`, plus
       `2 * loeschianNorm (u, v) = u^2 + v^2 + (u - v)^2`.
     - Strict unit separation `p ≠ q → 1 ≤ hexDistSq p q` on all distinct `A_2` lattice points.
     - Exact coordinate box bound `loeschianNorm (u, v) ≤ d2 → 3 * u^2 ≤ 4 * d2 ∧ 3 * v^2 ≤ 4 * d2`.
     - Exact preservation of `loeschianNorm` and `hexDistSq` under all `12` dihedral operations
       `d6Act k` and translations `+ t` (`D_6 ⋉ ℤ^2` planar lattice isometries), plus reflexivity
       and symmetry of unbounded `HexCongruentUnbounded`.
     - Exact symbolic bridge `(natHexDistSq p q : ℤ) = hexDistSq (p - (r, r)) (q - (r, r))`.
  2. **Finite Kernel `decide` Computations (explicitly disclosed):**
     - Computable `minSqDiamHex : Nat → Nat`, `h_hex : Nat → Nat`, and `Decidable` instances
       over Reuleaux lenses (bitmask-free sorted-code canonicalizer).
     - Exact values `minSqDiamHex 7 = 4`, `minSqDiamHex 10 = 9`, `minSqDiamHex 12 = 9`,
       `minSqDiamHex 13 = 12` and `h_hex 7 = 1`, `h_hex 10 = 15`, `h_hex 12 = 1`, `h_hex 13 = 1`,
       verified in the Lean 4 kernel via `decide` (pure kernel reduction, standard axioms only).
-/

set_option autoImplicit false
set_option warningAsError true

namespace Erdos103Hex

/-! ## 1. Unbounded `A_2` Eisenstein Lattice & Universal Symbolic Lemmas (Zero `decide`) -/

/-- Squared Euclidean norm `u^2 - u*v + v^2` on the `A_2` Eisenstein lattice `ℤ × ℤ` (OEIS A003136). -/
def loeschianNorm (p : Int × Int) : Int :=
  p.1 * p.1 - p.1 * p.2 + p.2 * p.2

/-- Squared Euclidean distance between two `A_2` lattice points in axial coordinates. -/
def hexDistSq (p q : Int × Int) : Int :=
  loeschianNorm (p.1 - q.1, p.2 - q.2)

theorem four_mul_loeschianNorm_u (u v : Int) :
    4 * loeschianNorm (u, v) = 3 * (u * u) + (2 * v - u) * (2 * v - u) := by
  dsimp [loeschianNorm]; grind

theorem four_mul_loeschianNorm_v (u v : Int) :
    4 * loeschianNorm (u, v) = 3 * (v * v) + (2 * u - v) * (2 * u - v) := by
  dsimp [loeschianNorm]; grind

theorem two_mul_loeschianNorm_three_sq (u v : Int) :
    2 * loeschianNorm (u, v) = u * u + v * v + (u - v) * (u - v) := by
  dsimp [loeschianNorm]; grind

theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have hmul : (-x) * (-x) = x * x := by grind
    rw [← hmul]; exact Int.mul_nonneg hneg hneg

theorem int_mul_self_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 1 ≤ x * x := by
  by_cases hpos : 1 ≤ x
  · have h := Int.mul_le_mul_of_nonneg_left hpos (by omega : (0 : Int) ≤ x); omega
  · have hneg : 1 ≤ -x := by omega
    have h := Int.mul_le_mul_of_nonneg_left hneg (by omega : (0 : Int) ≤ -x)
    have hmul : (-x) * (-x) = x * x := by grind
    omega

theorem hexDistSq_symm (p q : Int × Int) : hexDistSq p q = hexDistSq q p := by
  dsimp [hexDistSq, loeschianNorm]; grind

theorem hexDistSq_pos_of_ne {p q : Int × Int} (hne : p ≠ q) : 1 ≤ hexDistSq p q := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  have hid := two_mul_loeschianNorm_three_sq (p1 - q1) (p2 - q2)
  have h1 : 0 ≤ (p1 - q1) * (p1 - q1) := int_mul_self_nonneg _
  have h2 : 0 ≤ (p2 - q2) * (p2 - q2) := int_mul_self_nonneg _
  have h3 : 0 ≤ (p1 - q1 - (p2 - q2)) * (p1 - q1 - (p2 - q2)) := int_mul_self_nonneg _
  by_cases heq1 : p1 = q1
  · have hne2 : p2 - q2 ≠ 0 := by
      intro hsub; apply hne
      have heq2 : p2 = q2 := by omega
      subst heq1; subst heq2; rfl
    have hpos2 : 1 ≤ (p2 - q2) * (p2 - q2) := int_mul_self_pos_of_ne_zero hne2
    dsimp [hexDistSq]; omega
  · have hne1 : p1 - q1 ≠ 0 := by omega
    have hpos1 : 1 ≤ (p1 - q1) * (p1 - q1) := int_mul_self_pos_of_ne_zero hne1
    dsimp [hexDistSq]; omega

theorem loeschianNorm_coord_sq_bound {p : Int × Int} {d2 : Int} (h : loeschianNorm p ≤ d2) :
    3 * (p.1 * p.1) ≤ 4 * d2 ∧ 3 * (p.2 * p.2) ≤ 4 * d2 := by
  rcases p with ⟨u, v⟩
  have hu := four_mul_loeschianNorm_u u v
  have hv := four_mul_loeschianNorm_v u v
  have hsq1 : 0 ≤ (2 * v - u) * (2 * v - u) := int_mul_self_nonneg _
  have hsq2 : 0 ≤ (2 * u - v) * (2 * u - v) := int_mul_self_nonneg _
  dsimp at h ⊢; constructor <;> omega

def d6ActVal (k : Nat) (p : Int × Int) : Int × Int :=
  match k with
  | 0 => (p.1, p.2)
  | 1 => (p.1 - p.2, p.1)
  | 2 => (-p.2, p.1 - p.2)
  | 3 => (-p.1, -p.2)
  | 4 => (p.2 - p.1, -p.1)
  | 5 => (p.2, p.2 - p.1)
  | 6 => (p.2, p.1)
  | 7 => (p.1 - p.2, -p.2)
  | 8 => (-p.1, p.2 - p.1)
  | 9 => (-p.2, -p.1)
  | 10 => (p.2 - p.1, p.2)
  | _ => (p.1, p.1 - p.2)

def d6Act (k : Fin 12) (p : Int × Int) : Int × Int := d6ActVal k.val p

theorem loeschianNorm_d6Act (k : Fin 12) (p : Int × Int) :
    loeschianNorm (d6Act k p) = loeschianNorm p := by
  rcases k with ⟨v, hv⟩; rcases p with ⟨u, w⟩
  unfold d6Act d6ActVal loeschianNorm
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => grind
  | _ + 12 => omega

theorem d6Act_add (k : Fin 12) (p q : Int × Int) :
    d6Act k (p.1 + q.1, p.2 + q.2) =
      ((d6Act k p).1 + (d6Act k q).1, (d6Act k p).2 + (d6Act k q).2) := by
  rcases k with ⟨v, hv⟩; rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  unfold d6Act d6ActVal
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => grind
  | _ + 12 => omega

def hexAffine (k : Fin 12) (t p : Int × Int) : Int × Int :=
  let q := d6Act k p
  (q.1 + t.1, q.2 + t.2)

theorem hexDistSq_hexAffine (k : Fin 12) (t p q : Int × Int) :
    hexDistSq (hexAffine k t p) (hexAffine k t q) = hexDistSq p q := by
  have hlin : ((hexAffine k t p).1 - (hexAffine k t q).1,
               (hexAffine k t p).2 - (hexAffine k t q).2) =
              d6Act k (p.1 - q.1, p.2 - q.2) := by
    rcases k with ⟨v, hv⟩; rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩; rcases t with ⟨t1, t2⟩
    unfold hexAffine d6Act d6ActVal
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => grind
    | _ + 12 => omega
  unfold hexDistSq; rw [hlin, loeschianNorm_d6Act]

def d6InvVal : Nat → Nat
  | 0 => 0 | 1 => 5 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 1
  | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 10 | _ => 11

theorem d6InvVal_lt (v : Nat) : d6InvVal v < 12 := by
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => simp [d6InvVal]

def d6Inv (k : Fin 12) : Fin 12 := ⟨d6InvVal k.val, d6InvVal_lt k.val⟩

theorem d6Act_left_inv (k : Fin 12) (p : Int × Int) :
    d6Act (d6Inv k) (d6Act k p) = p := by
  rcases k with ⟨v, hv⟩; rcases p with ⟨x, y⟩
  unfold d6Inv d6Act d6InvVal d6ActVal
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => grind
  | _ + 12 => omega

def HexCongruentUnbounded (A B : List (Int × Int)) : Prop :=
  ∃ (k : Fin 12) (t : Int × Int),
    ∀ x : Int × Int, (∃ a ∈ A, hexAffine k t a = x) ↔ x ∈ B

theorem hexCongruentUnbounded_refl (A : List (Int × Int)) : HexCongruentUnbounded A A := by
  refine ⟨⟨0, by omega⟩, (0, 0), fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨a, ha, rfl⟩
    have heq : hexAffine ⟨0, by omega⟩ (0, 0) a = a := by
      rcases a with ⟨u, v⟩; unfold hexAffine d6Act d6ActVal; grind
    rwa [heq]
  · intro hx
    refine ⟨x, hx, ?_⟩
    rcases x with ⟨u, v⟩; unfold hexAffine d6Act d6ActVal; grind

theorem hexCongruentUnbounded_symm {A B : List (Int × Int)}
    (h : HexCongruentUnbounded A B) : HexCongruentUnbounded B A := by
  rcases h with ⟨k, t, hiff⟩
  let ki := d6Inv k
  let nt := d6Act ki (-t.1, -t.2)
  have hinv_all : ∀ a : Int × Int, hexAffine ki nt (hexAffine k t a) = a := by
    intro a
    unfold hexAffine
    rw [d6Act_add ki (d6Act k a) t, d6Act_left_inv k a]
    have hzero : ((d6Act ki t).1 + nt.1, (d6Act ki t).2 + nt.2) = (0, 0) := by
      have h0 := d6Act_add ki t (-t.1, -t.2)
      have hsub : (t.1 + -t.1, t.2 + -t.2) = (0, 0) := by grind
      rw [hsub] at h0
      have hzero_act : d6Act ki (0, 0) = (0, 0) := by
        rcases ki with ⟨kv, hkv⟩
        unfold d6Act d6ActVal
        match kv with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => grind
        | _ + 12 => omega
      rw [hzero_act] at h0
      exact h0.symm
    rcases a with ⟨ax, ay⟩
    have h1 : (d6Act ki t).1 + nt.1 = 0 := congrArg Prod.fst hzero
    have h2 : (d6Act ki t).2 + nt.2 = 0 := congrArg Prod.snd hzero
    grind
  refine ⟨ki, nt, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨b, hb, rfl⟩
    rcases (hiff b).mpr hb with ⟨a, ha, rfl⟩
    rwa [hinv_all a]
  · intro hx
    exact ⟨hexAffine k t x, (hiff _).mp ⟨x, hx, rfl⟩, hinv_all x⟩

/-! ## 2. Fast Shifted-`ℕ` Kernel Primitives & Exact Bridge Theorem -/

def natHexDistSq (p q : Nat × Nat) : Nat :=
  if Nat.ble q.1 p.1 then
    let du := Nat.sub p.1 q.1
    if Nat.ble q.2 p.2 then
      let dv := Nat.sub p.2 q.2
      Nat.sub (Nat.add (Nat.mul du du) (Nat.mul dv dv)) (Nat.mul du dv)
    else
      let dv := Nat.sub q.2 p.2
      Nat.add (Nat.add (Nat.mul du du) (Nat.mul dv dv)) (Nat.mul du dv)
  else
    let du := Nat.sub q.1 p.1
    if Nat.ble p.2 q.2 then
      let dv := Nat.sub q.2 p.2
      Nat.sub (Nat.add (Nat.mul du du) (Nat.mul dv dv)) (Nat.mul du dv)
    else
      let dv := Nat.sub p.2 q.2
      Nat.add (Nat.add (Nat.mul du du) (Nat.mul dv dv)) (Nat.mul du dv)

theorem nat_sq_ge_prod (a b : Nat) : a * b ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · have h1 : a * b ≤ b * b := Nat.mul_le_mul_right b h; omega
  · have h' : b ≤ a := by omega
    have h1 : a * b ≤ a * a := Nat.mul_le_mul_left a h'; omega

theorem natHexDistSq_eq_hexDistSq (p q : Nat × Nat) (r : Int) :
    (natHexDistSq p q : Int) =
      hexDistSq ((p.1 : Int) - r, (p.2 : Int) - r) ((q.1 : Int) - r, (q.2 : Int) - r) := by
  unfold natHexDistSq hexDistSq loeschianNorm
  rcases hu : Nat.ble q.1 p.1 with _ | _
  · have hu' : p.1 < q.1 := by
      have h := Nat.ble_eq (x := q.1) (y := p.1); rw [hu] at h; grind
    rcases hv : Nat.ble p.2 q.2 with _ | _
    · have hv' : q.2 < p.2 := by
        have h := Nat.ble_eq (x := p.2) (y := q.2); rw [hv] at h; grind
      simp only [Bool.false_eq_true, ↓reduceIte]
      change (((q.1 - p.1) * (q.1 - p.1) + (p.2 - q.2) * (p.2 - q.2) +
                (q.1 - p.1) * (p.2 - q.2) : Nat) : Int) = _
      grind
    · have hv' : p.2 ≤ q.2 := Nat.ble_eq.mp hv
      simp only [Bool.false_eq_true, ↓reduceIte]
      change (((q.1 - p.1) * (q.1 - p.1) + (q.2 - p.2) * (q.2 - p.2) -
                (q.1 - p.1) * (q.2 - p.2) : Nat) : Int) = _
      have hge := nat_sq_ge_prod (q.1 - p.1) (q.2 - p.2)
      grind
  · have hu' : q.1 ≤ p.1 := Nat.ble_eq.mp hu
    rcases hv : Nat.ble q.2 p.2 with _ | _
    · have hv' : p.2 < q.2 := by
        have h := Nat.ble_eq (x := q.2) (y := p.2); rw [hv] at h; grind
      simp only [Bool.false_eq_true, ↓reduceIte]
      change (((p.1 - q.1) * (p.1 - q.1) + (q.2 - p.2) * (q.2 - p.2) +
                (p.1 - q.1) * (q.2 - p.2) : Nat) : Int) = _
      grind
    · have hv' : q.2 ≤ p.2 := Nat.ble_eq.mp hv
      simp only [↓reduceIte]
      change (((p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2) -
                (p.1 - q.1) * (p.2 - q.2) : Nat) : Int) = _
      have hge := nat_sq_ge_prod (p.1 - q.1) (p.2 - q.2)
      grind

/-! ## 3. Bitmask-Free Reuleaux-Lens Solver & Decidable `minSqDiamHex` / `h_hex` -/

def d6ActShifted (off k : Nat) (p : Nat × Nat) : Nat × Nat :=
  let i := p.1; let j := p.2
  match k with
  | 0 => (Nat.add off i, Nat.add off j)
  | 1 => (Nat.sub (Nat.add off i) j, Nat.add off i)
  | 2 => (Nat.sub off j, Nat.sub (Nat.add off i) j)
  | 3 => (Nat.sub off i, Nat.sub off j)
  | 4 => (Nat.sub (Nat.add off j) i, Nat.sub off i)
  | 5 => (Nat.add off j, Nat.sub (Nat.add off j) i)
  | 6 => (Nat.add off j, Nat.add off i)
  | 7 => (Nat.sub (Nat.add off i) j, Nat.sub off j)
  | 8 => (Nat.sub off i, Nat.sub (Nat.add off j) i)
  | 9 => (Nat.sub off j, Nat.sub off i)
  | 10 => (Nat.sub (Nat.add off j) i, Nat.add off j)
  | _ => (Nat.add off i, Nat.sub (Nat.add off i) j)

def natMinFast (a b : Nat) : Nat := if Nat.ble a b then a else b
def ptEqFast (p q : Nat × Nat) : Bool := Nat.beq p.1 q.1 && Nat.beq p.2 q.2
def ptLeFast (p q : Nat × Nat) : Bool :=
  if Nat.beq p.1 q.1 then Nat.ble p.2 q.2 else Nat.ble p.1 q.1

def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if Nat.beq x y then y :: ys
    else if Nat.ble x y then x :: y :: ys
    else y :: insertSortedNat x ys

def shiftNormalizeCodes (stride : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | p :: ps =>
    let mu := ps.foldl (fun m q => natMinFast m q.1) p.1
    let mv := ps.foldl (fun m q => natMinFast m q.2) p.2
    (p :: ps).foldl (fun acc q =>
      insertSortedNat (Nat.add (Nat.mul (Nat.sub q.1 mu) stride) (Nat.sub q.2 mv)) acc) []

def listNatEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && listNatEq xs ys
  | _, _ => false

def listNatLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if Nat.beq x y then listNatLe xs ys else Nat.ble x y

def d6Ks : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

def canonicalHexCode (r : Nat) (pts : List (Nat × Nat)) : List Nat :=
  let off := Nat.mul 2 r
  let stride := Nat.add (Nat.mul 2 r) 1
  match d6Ks.map fun k => shiftNormalizeCodes stride (pts.map (d6ActShifted off k)) with
  | [] => []
  | c :: cs => cs.foldl (fun best cur => if listNatLe cur best then cur else best) c

def HexCongruentBounded (r : Nat) (A B : List (Nat × Nat)) : Prop :=
  canonicalHexCode r A = canonicalHexCode r B

instance instDecidableHexCongruentBounded (r : Nat) (A B : List (Nat × Nat)) :
    Decidable (HexCongruentBounded r A B) :=
  inferInstanceAs (Decidable (canonicalHexCode r A = canonicalHexCode r B))

def insertUniqueCode (c : List Nat) : List (List Nat) → List (List Nat)
  | [] => [c]
  | x :: xs => if listNatEq c x then x :: xs else x :: insertUniqueCode c xs

def isqrtFast (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | fuel + 1, acc =>
    let next := Nat.add acc 1
    if Nat.ble (Nat.mul next next) n then isqrtFast n fuel next else acc

def hexDiskRadius (d2 : Nat) : Nat :=
  let bound := Nat.div (Nat.mul 4 d2) 3
  isqrtFast bound bound 0

def hexDiskNat (r d2 : Nat) : List (Nat × Nat) :=
  let orig := (r, r)
  let coords := List.range (Nat.add (Nat.mul 2 r) 1)
  (coords.foldr (fun u acc => (coords.map fun v => (u, v)) ++ acc) []).filter fun p =>
    Nat.ble (natHexDistSq p orig) d2

def d6AroundCenter (r k : Nat) (p : Nat × Nat) : Nat × Nat :=
  let off := Nat.mul 2 r
  let img := d6ActShifted off k p
  let ctr := d6ActShifted off k (r, r)
  (Nat.sub (Nat.add img.1 r) ctr.1, Nat.sub (Nat.add img.2 r) ctr.2)

def canonicalVecAround (r : Nat) (p : Nat × Nat) : Nat × Nat :=
  match d6Ks.map fun k => d6AroundCenter r k p with
  | [] => p
  | c :: cs => cs.foldl (fun best cur => if ptLeFast cur best then cur else best) c

def containsPtFast (q : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => false
  | x :: xs => ptEqFast q x || containsPtFast q xs

def shellOrbitRepsNat (r d2 : Nat) : List (Nat × Nat) :=
  let orig := (r, r)
  let shell := (hexDiskNat r d2).filter fun p => Nat.beq (natHexDistSq p orig) d2
  shell.foldl (fun acc p =>
    let rep := canonicalVecAround r p
    if containsPtFast rep acc then acc else rep :: acc) []

def cliquesLens (d2 : Nat) : Nat → Nat → List (Nat × Nat) → List (List (Nat × Nat))
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | _ + 1, _ + 1, [] => []
  | fuel + 1, k + 1, p :: rest =>
    if Nat.blt rest.length k then []
    else
      let nbrs := rest.filter fun q => Nat.ble (natHexDistSq p q) d2
      (cliquesLens d2 fuel k nbrs).map (p :: ·) ++ cliquesLens d2 fuel (k + 1) rest

def hexClassesAtDiamSq (n d2 : Nat) : List (List Nat) :=
  let r := hexDiskRadius d2
  let orig := (r, r)
  let disk := hexDiskNat r d2
  let reps := shellOrbitRepsNat r d2
  reps.foldl (fun classes rep =>
    let interior := disk.filter fun p =>
      !(ptEqFast p orig) && !(ptEqFast p rep) && Nat.ble (natHexDistSq p rep) d2
    let raw := cliquesLens d2 interior.length (Nat.sub n 2) interior
    raw.foldl (fun acc c => insertUniqueCode (canonicalHexCode r (orig :: rep :: c)) acc)
      classes) []

def findMinHexDiamAndCount (n : Nat) : Nat → Nat → Nat × Nat
  | d2, 0 => (d2, 0)
  | d2, fuel + 1 =>
    let cls := hexClassesAtDiamSq n d2
    match cls with
    | [] => findMinHexDiamAndCount n (Nat.add d2 1) fuel
    | _ => (d2, cls.length)

def minHexData (n : Nat) : Nat × Nat :=
  if Nat.ble n 1 then (0, 1)
  else
    let m := Nat.sub n 1
    findMinHexDiamAndCount n 1 (Nat.mul m m)

def minSqDiamHex (n : Nat) : Nat := (minHexData n).1
def h_hex (n : Nat) : Nat := (minHexData n).2

instance instDecidableMinSqDiamHexEq (n d2 : Nat) : Decidable (minSqDiamHex n = d2) :=
  Nat.decEq (minSqDiamHex n) d2

instance instDecidableHexCountEq (n m : Nat) : Decidable (h_hex n = m) :=
  Nat.decEq (h_hex n) m

/-! ## 4. Kernel-Verified Values (`decide`) -/

private theorem minHexData_seven : minHexData 7 = (4, 1) := by decide
private theorem minHexData_ten : minHexData 10 = (9, 15) := by decide
private theorem minHexData_twelve : minHexData 12 = (9, 1) := by decide
private theorem minHexData_thirteen : minHexData 13 = (12, 1) := by decide

theorem minSqDiamHex_seven : minSqDiamHex 7 = 4 := by simp [minSqDiamHex, minHexData_seven]
theorem minSqDiamHex_ten : minSqDiamHex 10 = 9 := by simp [minSqDiamHex, minHexData_ten]
theorem minSqDiamHex_twelve : minSqDiamHex 12 = 9 := by simp [minSqDiamHex, minHexData_twelve]
theorem minSqDiamHex_thirteen : minSqDiamHex 13 = 12 := by simp [minSqDiamHex, minHexData_thirteen]

theorem h_hex_seven : h_hex 7 = 1 := by simp [h_hex, minHexData_seven]
theorem h_hex_ten : h_hex 10 = 15 := by simp [h_hex, minHexData_ten]
theorem h_hex_twelve : h_hex 12 = 1 := by simp [h_hex, minHexData_twelve]
theorem h_hex_thirteen : h_hex 13 = 1 := by simp [h_hex, minHexData_thirteen]

#print axioms hexDistSq_pos_of_ne
#print axioms loeschianNorm_coord_sq_bound
#print axioms loeschianNorm_d6Act
#print axioms hexDistSq_hexAffine
#print axioms hexCongruentUnbounded_symm
#print axioms natHexDistSq_eq_hexDistSq
#print axioms minSqDiamHex_seven
#print axioms minSqDiamHex_ten
#print axioms minSqDiamHex_twelve
#print axioms minSqDiamHex_thirteen
#print axioms h_hex_seven
#print axioms h_hex_ten
#print axioms h_hex_twelve
#print axioms h_hex_thirteen

end Erdos103Hex
