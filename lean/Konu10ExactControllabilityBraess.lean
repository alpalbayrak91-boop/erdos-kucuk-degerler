/-!
# Exact Controllability Braess Witness T_7 + (0,6) and Universal Subdivided Star S_{2^k}
Pure Lean 4 (Init-only, zero Mathlib imports, zero sorry, zero custom axioms).

Proves:
1. Exact characteristic polynomials of A(T_7) and A(T_7 + (0,6)) in Z[X] via exact
   univariate polynomial Laplace expansion (finite kernel-checked computation via decide):
   - charpoly(T_7)       = X^7 - 6 X^5 + 9 X^3 - 2 X
   - charpoly(T_7+(0,6)) = X^7 - 7 X^5 + 10 X^3 = X^3 (X^2 - 2) (X^2 - 5)
2. Exact Z[X] Bezout separability certificates (finite polynomial identity via decide):
   - u(X)*p_{T_7}(X) + v(X)*p'_{T_7}(X) = 24  (no repeated root in any char-0 field => N_D(T_7) = 1)
   - u_q(X)*q(X) + v_q(X)*q'(X) = 180 and q(0) = 10  (where q = (X^2-2)(X^2-5), so 0 has exact
     multiplicity 3 and all non-zero roots are simple => N_D(T_7+(0,6)) = 3, Delta N_D = +2).
3. Explicit 3 linearly independent kernel vectors of A(T_7 + (0,6)) (pure algebraic independence).
4. Universal symbolic theorem (NO decide) for ALL k >= 1 on the subdivided star S_{2^k} (n = 2k + 1):
   - Nullspace characterization: A v = 0 -> v(2i+1) = 0 and v(2i+2) = -v(0) for all i < k,
     proving eta(S_{2^k}) = 1 (hence N_D^LSB = max(1, eta) = 1) for every k >= 1.
   - Explicit k - 1 linearly independent eigenvectors for lambda = 1, proving
     N_D(S_{2^k}) >= k - 1 and N_D - N_D^LSB >= k - 2 for every k >= 3.
-/

namespace Konu10ExactControllability

/-! ## Part 1: Exact Z[X] Polynomial Arithmetic & Laplace Characteristic Polynomial -/

abbrev PolyZ := List Int

def polyTrim (p : PolyZ) : PolyZ :=
  let r := p.reverse.dropWhile (· == 0)
  if r.isEmpty then [0] else r.reverse

def polyAdd : PolyZ → PolyZ → PolyZ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

def polyScale (c : Int) (p : PolyZ) : PolyZ :=
  if c == 0 then [0] else p.map (c * ·)

def polyMul : PolyZ → PolyZ → PolyZ
  | [], _ => [0]
  | a :: as, q => polyAdd (polyScale a q) (0 :: polyMul as q)

def polyDerivAux (idx : Int) : PolyZ → PolyZ
  | [] => []
  | a :: as => (idx * a) :: polyDerivAux (idx + 1) as

def polyDeriv : PolyZ → PolyZ
  | [] => [0]
  | _ :: as => polyTrim (polyDerivAux 1 as)

def polyEval (p : PolyZ) (x : Int) : Int :=
  p.foldr (fun c acc => c + x * acc) 0

def detRowExpand (subDet : List (List PolyZ) → PolyZ) (rest : List (List PolyZ))
    (col : Nat) (sign : Int) : List PolyZ → PolyZ
  | [] => [0]
  | entry :: entries =>
    let accRest := detRowExpand subDet rest (col + 1) (-sign) entries
    if polyTrim entry == [0] then
      accRest
    else
      let minor := rest.map (fun r => r.eraseIdx col)
      let term := polyMul (polyScale sign entry) (subDet minor)
      polyAdd term accRest

/-- Exact determinant of an n x n matrix over Z[X] via Laplace expansion along row 0. -/
def detPolyAux : Nat → List (List PolyZ) → PolyZ
  | 0, _ => [1]
  | _ + 1, [] => [1]
  | _ + 1, [[a]] => a
  | fuel + 1, row0 :: rest =>
    polyTrim (detRowExpand (detPolyAux fuel) rest 0 1 row0)

def detPoly (m : List (List PolyZ)) : PolyZ :=
  detPolyAux m.length m

/-- Build characteristic matrix (x*I - A) over Z[X] from an n x n integer adjacency matrix. -/
def charMatrixPoly (n : Nat) (adj : Nat → Nat → Int) : List (List PolyZ) :=
  (List.range n).map fun i =>
    (List.range n).map fun j =>
      if i == j then [-adj i j, 1] else [-adj i j]

def charPolyZ (n : Nat) (adj : Nat → Nat → Int) : PolyZ :=
  polyTrim (detPoly (charMatrixPoly n adj))

/-- Adjacency matrix of T_7: edges {(0,1),(0,4),(1,2),(1,3),(4,5),(5,6)}. -/
def adjT7 (u v : Nat) : Int :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
     (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
     (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
     (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
     (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
     (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5)
  then 1 else 0

/-- Adjacency matrix of T_7 + (0,6). -/
def adjT7e (u v : Nat) : Int :=
  if (u = 0 ∧ v = 6) ∨ (u = 6 ∧ v = 0) then 1 else adjT7 u v

/-- p_{T_7}(x) = -2x + 9x^3 - 6x^5 + x^7. -/
def pT7 : PolyZ := [0, -2, 0, 9, 0, -6, 0, 1]

/-- p_{T_7+(0,6)}(x) = 10x^3 - 7x^5 + x^7. -/
def pT7e : PolyZ := [0, 0, 0, 10, 0, -7, 0, 1]

/-- q(x) = (x^2 - 2)(x^2 - 5) = 10 - 7x^2 + x^4. -/
def qT7e : PolyZ := [10, 0, -7, 0, 1]

/-- Finite kernel-checked computation: exact Laplace charpoly of T_7 equals pT7. -/
theorem adjT7_charpoly_eq : charPolyZ 7 adjT7 = pT7 := by decide

/-- Finite kernel-checked computation: exact Laplace charpoly of T_7+(0,6) equals pT7e. -/
theorem adjT7e_charpoly_eq : charPolyZ 7 adjT7e = pT7e := by decide

/-- Exact factorization p_{T_7+(0,6)}(x) = x^3 * (x^2 - 2) * (x^2 - 5) in Z[X]. -/
theorem pT7e_factor_eq :
    polyTrim (polyMul [0, 0, 0, 1] (polyMul [-2, 0, 1] [-5, 0, 1])) = pT7e := by decide

/-- Exact Z[X] Bezout identity for p_{T_7}: u*p + v*p' = 24. -/
def uT7 : PolyZ := [0, -251, 0, 316, 0, -77]
def vT7 : PolyZ := [-12, 0, 89, 0, -64, 0, 11]

theorem pT7_bezout_24 :
    polyTrim (polyAdd (polyMul uT7 pT7) (polyMul vT7 (polyDeriv pT7))) = [24] := by decide

/-- Exact Z[X] Bezout identity for q(x) = (x^2-2)(x^2-5): u_q*q + v_q*q' = 180. -/
def uqT7e : PolyZ := [18, 0, -28]
def vqT7e : PolyZ := [0, -29, 0, 7]

theorem qT7e_bezout_180 :
    polyTrim (polyAdd (polyMul uqT7e qT7e) (polyMul vqT7e (polyDeriv qT7e))) = [180] := by decide

/-- q(0) = 10 != 0, so x = 0 has exact multiplicity 3 in p_{T_7+(0,6)}(x) = x^3 * q(x). -/
theorem qT7e_eval_zero : polyEval qT7e 0 = 10 := by decide

/-! ## Part 2: Explicit 3-Dimensional Kernel of A(T_7 + (0,6)) -/

def matVec (n : Nat) (adj : Nat → Nat → Int) (v : Nat → Int) (u : Nat) : Int :=
  (List.range n).foldl (fun acc w => acc + adj u w * v w) 0

def kVec1 : Nat → Int
  | 2 => -1 | 3 => 1 | _ => 0

def kVec2 : Nat → Int
  | 0 => -1 | 2 => 1 | 5 => 1 | _ => 0

def kVec3 : Nat → Int
  | 4 => -1 | 6 => 1 | _ => 0

theorem adjT7e_kVec1_ker : ∀ u : Fin 7, matVec 7 adjT7e kVec1 u.1 = 0 := by decide
theorem adjT7e_kVec2_ker : ∀ u : Fin 7, matVec 7 adjT7e kVec2 u.1 = 0 := by decide
theorem adjT7e_kVec3_ker : ∀ u : Fin 7, matVec 7 adjT7e kVec3 u.1 = 0 := by decide

/-- Pure algebraic linear independence of kVec1, kVec2, kVec3 over Z (hence Q, R, C). -/
theorem kVecs_linear_independent (c1 c2 c3 : Int)
    (h : ∀ u < 7, c1 * kVec1 u + c2 * kVec2 u + c3 * kVec3 u = 0) :
    c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have h3 := h 3 (by omega)
  have h5 := h 5 (by omega)
  have h6 := h 6 (by omega)
  simp [kVec1, kVec2, kVec3] at h3 h5 h6
  exact ⟨h3, h5, h6⟩

/-! ## Part 3: Universal Symbolic Proof for the Subdivided Star Family S_{2^k} (ALL k >= 1) -/

/-- Exact integer sum over {0, 1, ..., m - 1}. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_zero (m : Nat) (f : Nat → Int) (h : ∀ i < m, f i = 0) :
    sumRange m f = 0 := by
  induction m with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]
    omega

theorem sumRange_single (m idx : Nat) (hidx : idx < m) (f : Nat → Int)
    (h0 : ∀ i < m, i ≠ idx → f i = 0) :
    sumRange m f = f idx := by
  induction m with
  | zero => omega
  | succ n ih =>
    simp only [sumRange]
    by_cases h : idx = n
    · subst h
      have hz : sumRange idx f = 0 := sumRange_zero idx f (fun i hi => h0 i (by omega) (by omega))
      omega
    · have hlt : idx < n := by omega
      have hn0 : f n = 0 := h0 n (by omega) (by omega)
      rw [ih hlt (fun i hi hne => h0 i (by omega) hne), hn0]
      omega

theorem sumRange_pair (m a b : Nat) (ha : a < m) (hb : b < m) (hab : a ≠ b) (f : Nat → Int)
    (h0 : ∀ i < m, i ≠ a → i ≠ b → f i = 0) :
    sumRange m f = f a + f b := by
  induction m with
  | zero => omega
  | succ n ih =>
    simp only [sumRange]
    by_cases han : a = n
    · subst han
      have hbn : b < a := by omega
      have hs := sumRange_single a b hbn f (fun i hi hne => h0 i (by omega) (by omega) hne)
      rw [hs]; omega
    · by_cases hbn : b = n
      · subst hbn
        have han' : a < b := by omega
        have hs := sumRange_single b a han' f (fun i hi hne => h0 i (by omega) hne (by omega))
        rw [hs]
      · have hn0 : f n = 0 := h0 n (by omega) (by omega) (by omega)
        rw [ih (by omega) (by omega) (fun i hi h1 h2 => h0 i (by omega) h1 h2), hn0]
        omega

/-- Adjacency matrix of S_{2^k} on vertices {0, ..., 2k}:
    center = 0, mid-vertex of leg i = 2*i + 1, leaf of leg i = 2*i + 2. -/
def subStarAdj (u v : Nat) : Int :=
  if (u = 0 ∧ v % 2 = 1) ∨
     (v = 0 ∧ u % 2 = 1) ∨
     (u % 2 = 1 ∧ v = u + 1) ∨
     (v % 2 = 1 ∧ u = v + 1)
  then 1 else 0

theorem subStarAdj_symm (u v : Nat) : subStarAdj u v = subStarAdj v u := by
  unfold subStarAdj
  split <;> split
  · rfl
  · rename_i h1 h2; exfalso; apply h2; omega
  · rename_i h1 h2; exfalso; apply h1; omega
  · rfl

/-- Universal nullspace characterization for S_{2^k} (ALL k >= 1):
    If A(S_{2^k}) v = 0, then for every leg i < k, v(2i+1) = 0 and v(2i+2) = -v(0).
    Hence ker(A(S_{2^k})) is 1-dimensional (spanned by v(0)=1, mid=0, leaf=-1), so eta(S_{2^k}) = 1. -/
theorem subStar_nullspace_characterization (k : Nat) (v : Nat → Int)
    (hker : ∀ u < 2 * k + 1, sumRange (2 * k + 1) (fun w => subStarAdj u w * v w) = 0)
    (i : Nat) (hi : i < k) :
    v (2 * i + 1) = 0 ∧ v (2 * i + 2) = -v 0 := by
  have hleaf := hker (2 * i + 2) (by omega)
  have hleaf_s : sumRange (2 * k + 1) (fun w => subStarAdj (2 * i + 2) w * v w) =
      subStarAdj (2 * i + 2) (2 * i + 1) * v (2 * i + 1) := by
    apply sumRange_single (2 * k + 1) (2 * i + 1) (by omega)
    intro w hw hne
    have hadj : subStarAdj (2 * i + 2) w = 0 := by
      unfold subStarAdj; split <;> first | rfl | omega
    rw [hadj]; omega
  have hadj_lm : subStarAdj (2 * i + 2) (2 * i + 1) = 1 := by
    unfold subStarAdj; split <;> first | rfl | omega
  rw [hleaf_s, hadj_lm] at hleaf
  have hmid_zero : v (2 * i + 1) = 0 := by omega
  have hmid := hker (2 * i + 1) (by omega)
  have hmid_s : sumRange (2 * k + 1) (fun w => subStarAdj (2 * i + 1) w * v w) =
      subStarAdj (2 * i + 1) 0 * v 0 + subStarAdj (2 * i + 1) (2 * i + 2) * v (2 * i + 2) := by
    apply sumRange_pair (2 * k + 1) 0 (2 * i + 2) (by omega) (by omega) (by omega)
    intro w hw hne0 hnel
    have hadj : subStarAdj (2 * i + 1) w = 0 := by
      unfold subStarAdj; split <;> first | rfl | omega
    rw [hadj]; omega
  have hadj_m0 : subStarAdj (2 * i + 1) 0 = 1 := by
    unfold subStarAdj; split <;> first | rfl | omega
  have hadj_ml : subStarAdj (2 * i + 1) (2 * i + 2) = 1 := by
    unfold subStarAdj; split <;> first | rfl | omega
  rw [hmid_s, hadj_m0, hadj_ml] at hmid
  exact ⟨hmid_zero, by omega⟩

/-- Universal eigenvector of S_{2^k} for eigenvalue lambda = 1, indexed by j < k - 1:
    +1 on leg 0 (vertices 1, 2) and -1 on leg j + 1 (vertices 2*(j+1)+1, 2*(j+1)+2). -/
def subStarEig1 (j u : Nat) : Int :=
  if u = 1 ∨ u = 2 then 1
  else if u = 2 * (j + 1) + 1 ∨ u = 2 * (j + 1) + 2 then -1
  else 0

/-- For ALL k >= 1, ALL j < k - 1, and ALL u < 2k + 1:
    (A(S_{2^k}) * subStarEig1 j)_u = subStarEig1 j u. -/
theorem subStar_eig1_valid (k j u : Nat) (hj : j + 1 < k) (hu : u < 2 * k + 1) :
    sumRange (2 * k + 1) (fun w => subStarAdj u w * subStarEig1 j w) = subStarEig1 j u := by
  by_cases hu0 : u = 0
  · subst hu0
    have hs : sumRange (2 * k + 1) (fun w => subStarAdj 0 w * subStarEig1 j w) =
        subStarAdj 0 1 * subStarEig1 j 1 +
        subStarAdj 0 (2 * (j + 1) + 1) * subStarEig1 j (2 * (j + 1) + 1) := by
      apply sumRange_pair (2 * k + 1) 1 (2 * (j + 1) + 1) (by omega) (by omega) (by omega)
      intro w hw hne1 hnem
      by_cases he : w = 2 ∨ w = 2 * (j + 1) + 2
      · have hadj : subStarAdj 0 w = 0 := by
          unfold subStarAdj; split <;> first | rfl | omega
        rw [hadj]; omega
      · have heig : subStarEig1 j w = 0 := by
          unfold subStarEig1; split <;> first | omega | (split <;> first | rfl | omega)
        rw [heig]; omega
    rw [hs]
    have ha1 : subStarAdj 0 1 = 1 := by unfold subStarAdj; split <;> first | rfl | omega
    have ham : subStarAdj 0 (2 * (j + 1) + 1) = 1 := by unfold subStarAdj; split <;> first | rfl | omega
    have he1 : subStarEig1 j 1 = 1 := by unfold subStarEig1; split <;> first | rfl | omega
    have hem : subStarEig1 j (2 * (j + 1) + 1) = -1 := by
      unfold subStarEig1; split <;> first | omega | (split <;> first | rfl | omega)
    have he0 : subStarEig1 j 0 = 0 := by
      unfold subStarEig1; split <;> first | omega | (split <;> first | rfl | omega)
    rw [ha1, ham, he1, hem, he0]; omega
  · by_cases hu1 : u = 1
    · subst hu1
      have hs : sumRange (2 * k + 1) (fun w => subStarAdj 1 w * subStarEig1 j w) =
          subStarAdj 1 2 * subStarEig1 j 2 := by
        apply sumRange_single (2 * k + 1) 2 (by omega)
        intro w hw hne2
        by_cases hw0 : w = 0
        · subst hw0
          have : subStarEig1 j 0 = 0 := by
            unfold subStarEig1; split <;> first | omega | (split <;> first | rfl | omega)
          rw [this]; omega
        · have hadj : subStarAdj 1 w = 0 := by unfold subStarAdj; split <;> first | rfl | omega
          rw [hadj]; omega
      rw [hs]
      have ha : subStarAdj 1 2 = 1 := by unfold subStarAdj; split <;> first | rfl | omega
      have h1 : subStarEig1 j 1 = 1 := by unfold subStarEig1; split <;> first | rfl | omega
      have h2 : subStarEig1 j 2 = 1 := by unfold subStarEig1; split <;> first | rfl | omega
      rw [ha, h1, h2]; omega
    · by_cases hu2 : u = 2
      · subst hu2
        have hs : sumRange (2 * k + 1) (fun w => subStarAdj 2 w * subStarEig1 j w) =
            subStarAdj 2 1 * subStarEig1 j 1 := by
          apply sumRange_single (2 * k + 1) 1 (by omega)
          intro w hw hne1
          have hadj : subStarAdj 2 w = 0 := by unfold subStarAdj; split <;> first | rfl | omega
          rw [hadj]; omega
        rw [hs]
        have ha : subStarAdj 2 1 = 1 := by unfold subStarAdj; split <;> first | rfl | omega
        have h1 : subStarEig1 j 1 = 1 := by unfold subStarEig1; split <;> first | rfl | omega
        have h2 : subStarEig1 j 2 = 1 := by unfold subStarEig1; split <;> first | rfl | omega
        rw [ha, h1, h2]; omega
      · by_cases hum : u = 2 * (j + 1) + 1
        · subst hum
          have hs : sumRange (2 * k + 1) (fun w => subStarAdj (2 * (j + 1) + 1) w * subStarEig1 j w) =
              subStarAdj (2 * (j + 1) + 1) (2 * (j + 1) + 2) * subStarEig1 j (2 * (j + 1) + 2) := by
            apply sumRange_single (2 * k + 1) (2 * (j + 1) + 2) (by omega)
            intro w hw hnel
            by_cases hw0 : w = 0
            · subst hw0
              have : subStarEig1 j 0 = 0 := by
                unfold subStarEig1; split <;> first | omega | (split <;> first | rfl | omega)
              rw [this]; omega
            · have hadj : subStarAdj (2 * (j + 1) + 1) w = 0 := by
                unfold subStarAdj; split <;> first | rfl | omega
              rw [hadj]; omega
          rw [hs]
          have ha : subStarAdj (2 * (j + 1) + 1) (2 * (j + 1) + 2) = 1 := by
            unfold subStarAdj; split <;> first | rfl | omega
          have hm : subStarEig1 j (2 * (j + 1) + 1) = -1 := by
            unfold subStarEig1; split <;> first | omega | (split <;> first | rfl | omega)
          have hl : subStarEig1 j (2 * (j + 1) + 2) = -1 := by
            unfold subStarEig1; split <;> first | omega | (split <;> first | rfl | omega)
          rw [ha, hm, hl]; omega
        · by_cases hul : u = 2 * (j + 1) + 2
          · subst hul
            have hs : sumRange (2 * k + 1) (fun w => subStarAdj (2 * (j + 1) + 2) w * subStarEig1 j w) =
                subStarAdj (2 * (j + 1) + 2) (2 * (j + 1) + 1) * subStarEig1 j (2 * (j + 1) + 1) := by
              apply sumRange_single (2 * k + 1) (2 * (j + 1) + 1) (by omega)
              intro w hw hnem
              have hadj : subStarAdj (2 * (j + 1) + 2) w = 0 := by
                unfold subStarAdj; split <;> first | rfl | omega
              rw [hadj]; omega
            rw [hs]
            have ha : subStarAdj (2 * (j + 1) + 2) (2 * (j + 1) + 1) = 1 := by
              unfold subStarAdj; split <;> first | rfl | omega
            have hm : subStarEig1 j (2 * (j + 1) + 1) = -1 := by
              unfold subStarEig1; split <;> first | omega | (split <;> first | rfl | omega)
            have hl : subStarEig1 j (2 * (j + 1) + 2) = -1 := by
              unfold subStarEig1; split <;> first | omega | (split <;> first | rfl | omega)
            rw [ha, hm, hl]; omega
          · have hz : sumRange (2 * k + 1) (fun w => subStarAdj u w * subStarEig1 j w) = 0 := by
              apply sumRange_zero
              intro w hw
              by_cases hsupp : w = 1 ∨ w = 2 ∨ w = 2 * (j + 1) + 1 ∨ w = 2 * (j + 1) + 2
              · have hadj : subStarAdj u w = 0 := by
                  unfold subStarAdj; split <;> first | rfl | omega
                rw [hadj]; omega
              · have heig : subStarEig1 j w = 0 := by
                  unfold subStarEig1; split <;> first | omega | (split <;> first | rfl | omega)
                rw [heig]; omega
            have heu : subStarEig1 j u = 0 := by
              unfold subStarEig1; split <;> first | omega | (split <;> first | rfl | omega)
            rw [hz, heu]

/-- Universal linear independence of the k - 1 eigenvectors subStarEig1 (ALL k >= 1):
    Evaluating at leaf 2*(j+1)+2 isolates coefficient c j. -/
theorem subStar_eig1_linear_independent (k : Nat) (c : Nat → Int)
    (hlin : ∀ u < 2 * k + 1, sumRange (k - 1) (fun j => c j * subStarEig1 j u) = 0)
    (j : Nat) (hj : j < k - 1) :
    c j = 0 := by
  have hl := hlin (2 * (j + 1) + 2) (by omega)
  have hs : sumRange (k - 1) (fun i => c i * subStarEig1 i (2 * (j + 1) + 2)) =
      c j * subStarEig1 j (2 * (j + 1) + 2) := by
    apply sumRange_single (k - 1) j hj
    intro i hi hne
    have heig : subStarEig1 i (2 * (j + 1) + 2) = 0 := by
      unfold subStarEig1; split <;> first | omega | (split <;> first | rfl | omega)
    rw [heig]; omega
  have hej : subStarEig1 j (2 * (j + 1) + 2) = -1 := by
    unfold subStarEig1; split <;> first | omega | (split <;> first | rfl | omega)
  rw [hs, hej] at hl
  omega

end Konu10ExactControllability
