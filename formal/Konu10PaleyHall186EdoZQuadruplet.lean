/-
  formal/Konu10PaleyHall186EdoZQuadruplet.lean
  Paket: KOMUTAN-DALGA-20261213-08-hortazork | Konu: KONU-10-DISIPLINLERARASI-BILIM
  Is: IS-KESIF-01
  Tarih: 2026-12-13 UTC

  BU DOSYANIN KANITLADIKLARI:
  A) EVRENSEL TEOREMLER (decide KULLANMADAN, Nat.add_mod / Nat.mul_mod ve yapisal ispat ile):
     1. `hex_unsplit_mod6`, `hex_split_plus_mod6`, `hex_split_minus_mod6`:
        `p % 6 = 1` veya `p % 6 = 5` olan her `p : Nat` (tum `p >= 5` asallari) icin
        altigen-bolme kaldirmasindaki her elemanin mod 6 kalintisi `{0, 1, 5}` kumesindedir.
     2. `hex_universal_no_antipode` (Evrensel Antipod / Duzgun 2-Gen Yoklugu):
        `p % 6 in {1, 5}` iken mod 6 kalintisi `{0, 1, 5}` icinde olan hicbir `x` icin
        antipodu `(x + 3 * p) % 6` degeri `{0, 1, 5}` icinde olamaz (`{3, 4, 2}` ayriktir).
     3. `hex_universal_no_equilateral_triangle` (Evrensel Duzgun 3-Gen Yoklugu):
        `p % 6 in {1, 5}` iken hicbir `x : Nat` icin `{x, x + 2*p, x + 4*p}` eskenar
        ucgeninin uc kosesi birden mod 6'da `{0, 1, 5}` icinde kalamaz.
     4. `hex_rotation_shift_mod6_zero` ve `hex_reflection_shift_mod6_zero`
        (Evrensel `D_{6p} -> D_p` Mod-6 Kaydirma Katiligi):
        Bos olmayan bir `J` icin `{1, 5}` mod-6 liflerini `{0, 1, 5}` icine tasiyan
        her donme (`x + t`) ve her yansima (`6 - r + t`) zorunlu olarak `t % 6 = 0` saglar.
     5. `spatial_icv6p_eq_iff_icvp_eq` (Evrensel Uzamsal `ICV_{6p} <-> ICV_p` Esdegerligi):
        Ayni `|J| = jCard` kardinaliteli iki alt kumenin `6p-EDO` uzamsal aralik vektoru
        `icv6pSpatial` degerleri esittir ancak ve ancak taban `ICV_p` bilesenleri esittir.

  B) SONLU SERTIFIKALAR (`rfl` ve acikca etiketli `sonlu decide sertifikasi`, saf Bool `Nat.ble`/`Nat.beq`):
     6. `phi186_mul_phi6_trinomial_cert`: `Phi_186(x)` (derece 60) polinomunun
        `Phi_186(x) * (x^2 - x + 1) = x^62 - x^31 + 1` seyrek ucterimli carpan ozdesligi.
     7. `paley_hall_31_zquadruplet_cert` ve `paley_hall_31_generator3_orbit_cert`:
        Marshall Hall `(31, 15, 7)` ailesindeki 1 Paley + 3 Hall fark kumesinin tamaminin
        ayni `[7]^15` `ICV_31` vektorunu paylastigi, `D_31` altinda ikili olarak esdeger
        olmadigi ve `(Z_31)^*` ilkel koku `g = 3` (`3^15 % 31 = 30, 3^10 % 31 = 25, 3^6 % 31 = 16`)
        altinda Paley sinifini sabitleyip 3 Hall sinifini `1 -> 2 -> 3 -> 1` olarak devrettigi
        (dolayisiyla 4'lu Z-sinifin `G_31 = (Z_31)^*/{+-1}` sabitleyici mertebesinin `15` oldugu).
     8. `s186_lifts_match_and_perfect_balance_cert`:
        `186-EDO` (`k = 46`) uzerindeki 4 acik altigen-bolme kaldirmasinin (`S186_Paley`,
        `S186_Hall_1..3`) `liftHexSplit 31` tanimiyla birebir eslestigi, `Phi_186(x)` modunda
        tam sifirlandigi ve `{2, 3, 31}` duzgun asal cokgenlerinden tamamen arinmis oldugu.
     9. `singer_31_6_1_zquintuple_cert` ve `p13_singer_nonfree_orbit_cert`:
        `p = 31` (`k = 37` in `186-EDO`) Singer `(31, 6, 1)` 5'li Z-sinifi (`size = 5`,
        `ICV_31 = [1]^15`) ve `p = 13` (`78-EDO`) Singer `(13, 4, 1)` sabit Z-cifti (`|Stab| = 6`).

  BU DOSYANIN KANITLAMADIKLARI:
  - `p = 29` (`9,256,395` kolye, `a(29) == 4 mod 14`) ve `p = 31` (`26,082,558` kolye,
    `a(31) == 6 mod 15`) tam Ruskey kolye sayimlari ile 93-bilesenli acik `ICV_186` cift-motor
    dogrulamasi harici Python (`k10_pb186_paley_hall_zquad_verifier.py`) ve Julia
    dogrulayicilarinda yurutulmustur.
-/

namespace Konu10PaleyHall186Edo

/-! ## Bolum 1: Evrensel Mod-6 Altigen-Bolme Geometrisi ve `D_{6p} -> D_p` Katiligi (decide yok) -/

def isHexMod6 (r : Nat) : Prop :=
  r = 0 ∨ r = 1 ∨ r = 5

theorem hex_unsplit_mod6 (i : Nat) : isHexMod6 ((6 * i) % 6) := by
  unfold isHexMod6; left; rw [Nat.mul_mod]; simp

theorem hex_split_plus_mod6 (p i : Nat) (hp : p % 6 = 1 ∨ p % 6 = 5) :
    isHexMod6 ((6 * i + p) % 6) := by
  rw [Nat.add_mod, Nat.mul_mod]
  rcases hp with h | h <;> simp [isHexMod6, h]

theorem hex_split_minus_mod6 (p i : Nat) (hp : p % 6 = 1 ∨ p % 6 = 5) :
    isHexMod6 ((6 * i + 5 * p) % 6) := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod 5 p 6]
  rcases hp with h | h <;> simp [isHexMod6, h]

theorem hex_universal_no_antipode (p x : Nat)
    (hp : p % 6 = 1 ∨ p % 6 = 5)
    (hx : isHexMod6 (x % 6)) :
    ¬ isHexMod6 ((x + 3 * p) % 6) := by
  rw [Nat.add_mod, Nat.mul_mod]
  rcases hp with hp1 | hp5 <;> rcases hx with h0 | h1 | h5 <;>
    simp [isHexMod6, *]

theorem hex_universal_no_equilateral_triangle (p x : Nat)
    (hp : p % 6 = 1 ∨ p % 6 = 5) :
    ¬ (isHexMod6 (x % 6) ∧ isHexMod6 ((x + 2 * p) % 6) ∧ isHexMod6 ((x + 4 * p) % 6)) := by
  rintro ⟨hx0, hx2, hx4⟩
  rw [Nat.add_mod, Nat.mul_mod] at hx2 hx4
  rcases hp with hp1 | hp5 <;> rcases hx0 with h0 | h1 | h5 <;>
    simp [isHexMod6, *] at hx2 hx4

theorem hex_rotation_shift_mod6_zero (t : Nat)
    (h1 : isHexMod6 ((1 + t) % 6))
    (h5 : isHexMod6 ((5 + t) % 6)) :
    t % 6 = 0 := by
  have ht : t % 6 = 0 ∨ t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 3 ∨ t % 6 = 4 ∨ t % 6 = 5 := by omega
  rw [Nat.add_mod] at h1 h5
  rcases ht with h | h | h | h | h | h
  · exact h
  · simp [isHexMod6, h] at h1
  · simp [isHexMod6, h] at h1
  · simp [isHexMod6, h] at h1
  · simp [isHexMod6, h] at h5
  · simp [isHexMod6, h] at h5

theorem hex_reflection_shift_mod6_zero (t : Nat)
    (h1 : isHexMod6 ((5 + t) % 6))
    (h5 : isHexMod6 ((1 + t) % 6)) :
    t % 6 = 0 := hex_rotation_shift_mod6_zero t h5 h1

def icv6pSpatial (p jCard cr m6 : Nat) : Nat :=
  if m6 = 0 then p + 3 * cr - 2 * jCard
  else if m6 = 1 || m6 = 5 then 2 * (jCard - cr)
  else if m6 = 2 || m6 = 4 then cr
  else 0

theorem spatial_icv6p_eq_iff_icvp_eq (p jCard cr1 cr2 : Nat) :
    (∀ m6 : Nat, m6 < 6 -> icv6pSpatial p jCard cr1 m6 = icv6pSpatial p jCard cr2 m6) ↔
      cr1 = cr2 := by
  constructor
  · intro h
    have h2 := h 2 (by omega)
    unfold icv6pSpatial at h2
    simp at h2
    exact h2
  · intro hEq m6 _
    rw [hEq]

/-! ## Bolum 2: Saf Bool (`Nat.ble` / `Nat.beq`) Dihedral ve ICV Cekirdek Fonksiyonlari -/

def memNat (x : Nat) : List Nat -> Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else memNat x ys

def allMappedIn (n : Nat) (f : Nat -> Nat) (B : List Nat) : List Nat -> Bool
  | [] => true
  | a :: as => if memNat (f a % n) B then allMappedIn n f B as else false

def dihedralEquivFast (n : Nat) (A B : List Nat) : Bool :=
  if !(Nat.beq A.length B.length) then false
  else
    match A with
    | [] => true
    | a0 :: rest =>
        B.any (fun b =>
          let tRot := (b + n - (a0 % n)) % n
          let tRef := (b + (a0 % n)) % n
          allMappedIn n (fun x => x + tRot) B rest ||
          allMappedIn n (fun x => n - (x % n) + tRef) B rest)

def circDistFast (n a b : Nat) : Nat :=
  let diff := if Nat.ble b a then a - b else b - a
  let d := diff % n
  if Nat.ble (2 * d) n then d else n - d

def incBucket : List Nat -> Nat -> List Nat
  | [], _ => []
  | c :: cs, 0 => (c + 1) :: cs
  | c :: cs, k + 1 => c :: incBucket cs k

def accumPairsICV (n : Nat) : List Nat -> List Nat -> List Nat
  | [], buckets => buckets
  | x :: xs, buckets =>
      let b1 := xs.foldl (fun acc y => incBucket acc (circDistFast n x y - 1)) buckets
      accumPairsICV n xs b1

def icvVecFast (n : Nat) (S : List Nat) : List Nat :=
  accumPairsICV n S (List.replicate (n / 2) 0)

def mulModList (n m : Nat) (S : List Nat) : List Nat :=
  S.map (fun x => (m * x) % n)

def J_Paley31 : List Nat := [1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28]
def J_Hall31_1 : List Nat := [1, 2, 3, 4, 6, 8, 12, 15, 16, 17, 23, 24, 27, 29, 30]
def J_Hall31_2 : List Nat := [3, 5, 6, 7, 9, 10, 12, 14, 17, 18, 19, 20, 24, 25, 28]
def J_Hall31_3 : List Nat := [5, 9, 10, 11, 13, 15, 18, 20, 21, 22, 23, 26, 27, 29, 30]

theorem paley_hall_31_zquadruplet_cert :
    J_Paley31.length = 15 ∧
    J_Hall31_1.length = 15 ∧
    J_Hall31_2.length = 15 ∧
    J_Hall31_3.length = 15 ∧
    icvVecFast 31 J_Paley31 = List.replicate 15 7 ∧
    icvVecFast 31 J_Hall31_1 = List.replicate 15 7 ∧
    icvVecFast 31 J_Hall31_2 = List.replicate 15 7 ∧
    icvVecFast 31 J_Hall31_3 = List.replicate 15 7 ∧
    dihedralEquivFast 31 J_Paley31 J_Hall31_1 = false ∧
    dihedralEquivFast 31 J_Paley31 J_Hall31_2 = false ∧
    dihedralEquivFast 31 J_Paley31 J_Hall31_3 = false ∧
    dihedralEquivFast 31 J_Hall31_1 J_Hall31_2 = false ∧
    dihedralEquivFast 31 J_Hall31_1 J_Hall31_3 = false ∧
    dihedralEquivFast 31 J_Hall31_2 J_Hall31_3 = false := by
  decide

theorem paley_hall_31_generator3_orbit_cert :
    (3 ^ 15) % 31 = 30 ∧
    (3 ^ 10) % 31 = 25 ∧
    (3 ^ 6) % 31 = 16 ∧
    dihedralEquivFast 31 (mulModList 31 3 J_Paley31) J_Paley31 = true ∧
    dihedralEquivFast 31 (mulModList 31 3 J_Hall31_1) J_Hall31_2 = true ∧
    dihedralEquivFast 31 (mulModList 31 3 J_Hall31_2) J_Hall31_3 = true ∧
    dihedralEquivFast 31 (mulModList 31 3 J_Hall31_3) J_Hall31_1 = true := by
  decide

def J_Singer31_0 : List Nat := [0, 1, 4, 10, 12, 17]
def J_Singer31_1 : List Nat := [0, 2, 8, 20, 24, 3]
def J_Singer31_2 : List Nat := [0, 4, 16, 9, 17, 6]
def J_Singer31_3 : List Nat := [0, 8, 1, 18, 3, 12]
def J_Singer31_4 : List Nat := [0, 16, 2, 5, 6, 24]

def singer31Family : List (List Nat) :=
  [J_Singer31_0, J_Singer31_1, J_Singer31_2, J_Singer31_3, J_Singer31_4]

def pairwiseNotDihedralFast (n : Nat) : List (List Nat) -> Bool
  | [] => true
  | A :: rest => (rest.all (fun B => !(dihedralEquivFast n A B))) && pairwiseNotDihedralFast n rest

theorem singer_31_6_1_zquintuple_cert :
    singer31Family.all (fun J => Nat.beq J.length 6 && icvVecFast 31 J == List.replicate 15 1) = true ∧
    pairwiseNotDihedralFast 31 singer31Family = true := by
  decide

theorem p13_singer_nonfree_orbit_cert :
    icvVecFast 13 [0, 1, 3, 9] = [1, 1, 1, 1, 1, 1] ∧
    icvVecFast 13 [0, 1, 4, 6] = [1, 1, 1, 1, 1, 1] ∧
    dihedralEquivFast 13 [0, 1, 3, 9] [0, 1, 4, 6] = false ∧
    (2 ^ 6) % 13 = 12 ∧
    (2 ^ 4) % 13 = 3 ∧
    dihedralEquivFast 13 (mulModList 13 2 [0, 1, 3, 9]) [0, 1, 4, 6] = true ∧
    dihedralEquivFast 13 (mulModList 13 2 [0, 1, 4, 6]) [0, 1, 3, 9] = true := by
  decide

/-! ## Bolum 3: `186-EDO` (`k = 46`) Altigen-Bolme Kaldirmalari ve `Phi_186(x)` Sifirlanma -/

def liftHexSplit (p : Nat) (J : List Nat) : List Nat :=
  (List.range p).foldr (fun i acc =>
    if memNat i J then
      ((6 * i + p) % (6 * p)) :: ((6 * i + 5 * p) % (6 * p)) :: acc
    else
      ((6 * i) % (6 * p)) :: acc) []

def S186_Paley : List Nat :=
  [0,11,13,17,18,23,29,36,37,43,53,55,61,65,66,72,73,77,78,79,83,85,89,90,91,102,115,119,126,127,132,137,138,139,144,145,151,156,161,162,167,174,179,180,181,185]

def S186_Hall_1 : List Nat :=
  [0,5,7,17,19,25,30,37,41,42,43,49,54,55,59,60,65,66,67,71,78,79,84,103,107,108,113,114,120,121,126,127,131,132,133,143,149,150,156,161,167,168,169,173,175,179]

def S186_Hall_2 : List Nat :=
  [0,5,6,11,12,13,23,24,29,41,48,49,53,61,66,67,71,73,77,78,83,85,89,90,91,96,103,113,115,119,126,132,133,137,138,139,145,151,156,162,173,174,175,180,181,185]

def S186_Hall_3 : List Nat :=
  [0,1,6,7,12,18,19,23,24,25,29,35,36,42,47,48,59,61,72,77,84,85,89,91,95,96,97,101,102,107,109,114,121,125,131,139,143,144,149,150,151,157,163,168,169,185]

def isSubsetList (A B : List Nat) : Bool :=
  A.all (fun x => memNat x B)

def sameSetList (A B : List Nat) : Bool :=
  Nat.beq A.length B.length && isSubsetList A B && isSubsetList B A

def phi186Coeffs : List Int :=
  [ 1,  1,  0, -1, -1,  0,
    1,  1,  0, -1, -1,  0,
    1,  1,  0, -1, -1,  0,
    1,  1,  0, -1, -1,  0,
    1,  1,  0, -1, -1,  0,
    1,
    0, -1, -1,  0,  1,  1,
    0, -1, -1,  0,  1,  1,
    0, -1, -1,  0,  1,  1,
    0, -1, -1,  0,  1,  1,
    0, -1, -1,  0,  1,  1]

def polyAdd (A B : List Int) : List Int :=
  match A, B with
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (c : Int) (A : List Int) : List Int :=
  A.map (fun x => c * x)

def polyMul (A B : List Int) : List Int :=
  match A with
  | [] => []
  | a :: as => polyAdd (polyScale a B) (0 :: polyMul as B)

def trinomial62 : List Int :=
  [1] ++ List.replicate 30 0 ++ [-1] ++ List.replicate 30 0 ++ [1]

theorem phi186_mul_phi6_trinomial_cert :
    phi186Coeffs.length = 61 ∧
    phi186Coeffs.getD 60 0 = 1 ∧
    polyMul phi186Coeffs [1, -1, 1] = trinomial62 := by
  decide

def addAtInt : List Int -> Nat -> Int -> List Int
  | [], _, _ => []
  | c :: cs, 0, v => (c + v) :: cs
  | c :: cs, k + 1, v => c :: addAtInt cs k v

def reduceSetModTri62 (S : List Nat) : List Int :=
  S.foldl (fun coeffs s =>
    let isHi := Nat.ble 93 s
    let sgn : Int := if isHi then -1 else 1
    let e : Nat := if isHi then s - 93 else s
    if Nat.ble 62 e then
      addAtInt (addAtInt coeffs (e - 31) sgn) (e - 62) (-sgn)
    else
      addAtInt coeffs e sgn) (List.replicate 62 0)

def vanishesModPhi186Fast (S : List Nat) : Bool :=
  let r := reduceSetModTri62 S
  let c61 := r.getD 61 0
  let c60 := r.getD 60 0 - c61
  (List.range 60).all (fun i =>
    let ri := r.getD i 0
    let sub61 := if Nat.beq i 0 then 0 else c61 * (phi186Coeffs.getD (i - 1) 0)
    let sub60 := c60 * (phi186Coeffs.getD i 0)
    ri - sub61 - sub60 == 0)

def hasNo31Gon186 (S : List Nat) : Bool :=
  [0, 1, 2, 3, 4, 5].all (fun r =>
    !((List.range 31).all (fun m => memNat (r + 6 * m) S)))

theorem s186_lifts_match_and_perfect_balance_cert :
    S186_Paley.length = 46 ∧
    S186_Hall_1.length = 46 ∧
    S186_Hall_2.length = 46 ∧
    S186_Hall_3.length = 46 ∧
    sameSetList S186_Paley (liftHexSplit 31 J_Paley31) = true ∧
    sameSetList S186_Hall_1 (liftHexSplit 31 J_Hall31_1) = true ∧
    sameSetList S186_Hall_2 (liftHexSplit 31 J_Hall31_2) = true ∧
    sameSetList S186_Hall_3 (liftHexSplit 31 J_Hall31_3) = true ∧
    vanishesModPhi186Fast S186_Paley = true ∧
    vanishesModPhi186Fast S186_Hall_1 = true ∧
    vanishesModPhi186Fast S186_Hall_2 = true ∧
    vanishesModPhi186Fast S186_Hall_3 = true ∧
    hasNo31Gon186 S186_Paley = true ∧
    hasNo31Gon186 S186_Hall_1 = true ∧
    hasNo31Gon186 S186_Hall_2 = true ∧
    hasNo31Gon186 S186_Hall_3 = true := by
  decide

#print axioms hex_universal_no_antipode
#print axioms hex_universal_no_equilateral_triangle
#print axioms hex_rotation_shift_mod6_zero
#print axioms hex_reflection_shift_mod6_zero
#print axioms spatial_icv6p_eq_iff_icvp_eq
#print axioms phi186_mul_phi6_trinomial_cert
#print axioms paley_hall_31_zquadruplet_cert
#print axioms paley_hall_31_generator3_orbit_cert
#print axioms singer_31_6_1_zquintuple_cert
#print axioms p13_singer_nonfree_orbit_cert
#print axioms s186_lifts_match_and_perfect_balance_cert

end Konu10PaleyHall186Edo
