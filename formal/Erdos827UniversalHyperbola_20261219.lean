import Mathlib.Tactic.Ring

/-!
# Universal Rectangular-Hyperbola Antipodal Iso-Circumradiality & Cassini-Fibonacci Sequence
Companion formalization for Erdos Problem 827 (`FLEX-OM-DERIN-3B8A606E`).
Imports only `Mathlib.Tactic.Ring`; zero `sorry`, zero `decide`, zero `native_decide`.
-/

namespace Erdos827UniversalHyperbola

/-- Standard integer Fibonacci sequence `fib 0 = 0`, `fib 1 = 1`, `fib (n + 2) = fib (n + 1) + fib n`. -/
def fibZ : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => fibZ (n + 1) + fibZ n

/-- Even-index Cassini-Fibonacci lattice orbit `cassiniPt m` on `x^2 + x*y - y^2 = 1`:
    `cassiniPt 0 = (1, 0)` and `cassiniPt (m + 1) = T (cassiniPt m) = (x + y, x + 2*y)`,
    where `T = [[1, 1], [1, 2]] ∈ SL₂(ℤ)`. -/
def cassiniPt : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 => ((cassiniPt m).1 + (cassiniPt m).2, (cassiniPt m).1 + 2 * (cassiniPt m).2)

/-- Every `cassiniPt m` (`(1,0), (1,1), (2,3), (5,8), (13,21), ...`) lies on `x^2 + x*y - y^2 = 1`. -/
theorem cassiniPt_on_hyperbola (m : ℕ) :
    (cassiniPt m).1 ^ 2 + (cassiniPt m).1 * (cassiniPt m).2 - (cassiniPt m).2 ^ 2 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [cassiniPt]
    calc
      ((cassiniPt m).1 + (cassiniPt m).2) ^ 2 +
          ((cassiniPt m).1 + (cassiniPt m).2) * ((cassiniPt m).1 + 2 * (cassiniPt m).2) -
          ((cassiniPt m).1 + 2 * (cassiniPt m).2) ^ 2
        = (cassiniPt m).1 ^ 2 + (cassiniPt m).1 * (cassiniPt m).2 - (cassiniPt m).2 ^ 2 := by ring
      _ = 1 := ih

/-- Identification with Fibonacci coordinates: for all `m`, `cassiniPt (m + 1) = (F_{2m+1}, F_{2m+2})`. -/
theorem cassiniPt_succ_eq_fibZ (m : ℕ) :
    cassiniPt (m + 1) = (fibZ (2 * m + 1), fibZ (2 * m + 2)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : cassiniPt (m + 2) =
        ((cassiniPt (m + 1)).1 + (cassiniPt (m + 1)).2,
         (cassiniPt (m + 1)).1 + 2 * (cassiniPt (m + 1)).2) := rfl
    rw [h1, ih]
    have hf3 : fibZ (2 * (m + 1) + 1) = fibZ (2 * m + 1) + fibZ (2 * m + 2) := by
      have : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [this, fibZ]; ring
    have hf4 : fibZ (2 * (m + 1) + 2) = fibZ (2 * m + 1) + 2 * fibZ (2 * m + 2) := by
      have : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by omega
      rw [this, fibZ]
      have hprev : 2 * m + 2 + 1 = (2 * m + 1) + 2 := by omega
      rw [hprev, fibZ]; ring
    rw [hf3, hf4]

/-- Every pair `(F_{2m+1}, F_{2m+2})` lies on `x^2 + x * y - y^2 = 1`. -/
theorem cassini_even_fibonacci_on_hyperbola (m : ℕ) :
    (fibZ (2 * m + 1)) ^ 2 + fibZ (2 * m + 1) * fibZ (2 * m + 2) - (fibZ (2 * m + 2)) ^ 2 = 1 := by
  have h := cassiniPt_on_hyperbola (m + 1)
  rw [cassiniPt_succ_eq_fibZ] at h
  exact h

/-- Cayley-Hamilton recurrence `T^2 - 3*T + I = 0`: `cassiniPt (m + 2) = 3 * cassiniPt (m + 1) - cassiniPt m`. -/
theorem cassiniPt_cayley_hamilton (m : ℕ) :
    (cassiniPt (m + 2)).1 = 3 * (cassiniPt (m + 1)).1 - (cassiniPt m).1 ∧
    (cassiniPt (m + 2)).2 = 3 * (cassiniPt (m + 1)).2 - (cassiniPt m).2 := by
  dsimp only [cassiniPt]
  constructor <;> ring

/-- Squared Euclidean distance over any commutative ring `R`. -/
def distSq {R : Type*} [CommRing R] (p q : R × R) : R :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Signed twice-area determinant `(q.1 - p.1)*(r.2 - p.2) - (q.2 - p.2)*(r.1 - p.1)`. -/
def det2 {R : Type*} [CommRing R] (p q r : R × R) : R :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Every consecutive triple `(Q_m, Q_{m+1}, Q_{m+2})` on the Cassini-Fibonacci branch is an
    empty lattice triangle of signed twice-area `det2 = -1` (area `1/2`). -/
theorem cassiniPt_consec_det2_eq_neg_one (m : ℕ) :
    det2 (cassiniPt m) (cassiniPt (m + 1)) (cassiniPt (m + 2)) = -1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep :
        det2 (cassiniPt (m + 1)) (cassiniPt (m + 2)) (cassiniPt (m + 3)) =
          det2 (cassiniPt m) (cassiniPt (m + 1)) (cassiniPt (m + 2)) := by
      dsimp only [det2, cassiniPt]
      ring
    rw [hstep, ih]

/-- Step-2 Fibonacci recurrence `fibZ (k + 4) = 3 * fibZ (k + 2) - fibZ k`. -/
theorem fibZ_add_four (k : ℕ) :
    fibZ (k + 4) = 3 * fibZ (k + 2) - fibZ k := by
  have h4 : fibZ (k + 4) = fibZ (k + 3) + fibZ (k + 2) := rfl
  have h3 : fibZ (k + 3) = fibZ (k + 2) + fibZ (k + 1) := rfl
  have h2 : fibZ (k + 2) = fibZ (k + 1) + fibZ k := rfl
  rw [h4, h3]
  calc
    fibZ (k + 2) + fibZ (k + 1) + fibZ (k + 2)
      = 2 * fibZ (k + 2) + (fibZ (k + 1) + fibZ k) - fibZ k := by ring
    _ = 2 * fibZ (k + 2) + fibZ (k + 2) - fibZ k := by rw [← h2]
    _ = 3 * fibZ (k + 2) - fibZ k := by ring

/-- Exact Fibonacci closed forms for all step-1 and step-2 squared chord lengths on the Cassini orbit:
    `|Q_{m+1} - Q_m|^2 = F_{4m+1}` and `|Q_{m+2} - Q_m|^2 = 5 * F_{4m+3}`. -/
theorem cassiniPt_chord_fib_identities (m : ℕ) :
    distSq (cassiniPt m) (cassiniPt (m + 1)) = fibZ (4 * m + 1) ∧
    distSq (cassiniPt m) (cassiniPt (m + 2)) = 5 * fibZ (4 * m + 3) := by
  have h3 : ∀ n : ℕ,
      distSq (cassiniPt n) (cassiniPt (n + 1)) = fibZ (4 * n + 1) ∧
      distSq (cassiniPt (n + 1)) (cassiniPt (n + 2)) = fibZ (4 * n + 5) ∧
      distSq (cassiniPt n) (cassiniPt (n + 2)) = 5 * fibZ (4 * n + 3) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n ih =>
      rcases ih with ⟨ha, hb, hc⟩
      have h_first : distSq (cassiniPt (n + 1)) (cassiniPt (n + 2)) = fibZ (4 * (n + 1) + 1) := by
        have hidx : 4 * (n + 1) + 1 = 4 * n + 5 := by omega
        rw [hidx]; exact hb
      have h_step1_rec :
          distSq (cassiniPt (n + 2)) (cassiniPt (n + 3)) =
            7 * distSq (cassiniPt (n + 1)) (cassiniPt (n + 2)) -
              distSq (cassiniPt n) (cassiniPt (n + 1)) := by
        dsimp only [distSq, cassiniPt]
        ring
      have h_step2_clean :
          distSq (cassiniPt (n + 1)) (cassiniPt (n + 3)) =
            15 * distSq (cassiniPt (n + 1)) (cassiniPt (n + 2)) -
              distSq (cassiniPt n) (cassiniPt (n + 2)) := by
        dsimp only [distSq, cassiniPt]
        ring
      have hf5 : fibZ (4 * n + 5) = 3 * fibZ (4 * n + 3) - fibZ (4 * n + 1) := by
        have h := fibZ_add_four (4 * n + 1)
        have h1 : (4 * n + 1) + 4 = 4 * n + 5 := by omega
        have h2 : (4 * n + 1) + 2 = 4 * n + 3 := by omega
        rw [h1, h2] at h; exact h
      have hf7 : fibZ (4 * n + 7) = 3 * fibZ (4 * n + 5) - fibZ (4 * n + 3) := by
        have h := fibZ_add_four (4 * n + 3)
        have h1 : (4 * n + 3) + 4 = 4 * n + 7 := by omega
        have h2 : (4 * n + 3) + 2 = 4 * n + 5 := by omega
        rw [h1, h2] at h; exact h
      have hf9 : fibZ (4 * n + 9) = 3 * fibZ (4 * n + 7) - fibZ (4 * n + 5) := by
        have h := fibZ_add_four (4 * n + 5)
        have h1 : (4 * n + 5) + 4 = 4 * n + 9 := by omega
        have h2 : (4 * n + 5) + 2 = 4 * n + 7 := by omega
        rw [h1, h2] at h; exact h
      refine ⟨h_first, ?_, ?_⟩
      · have hidx9 : 4 * (n + 1) + 5 = 4 * n + 9 := by omega
        rw [hidx9, h_step1_rec, hb, ha, hf9, hf7, hf5]
        ring
      · have hidx7 : 4 * (n + 1) + 3 = 4 * n + 7 := by omega
        rw [hidx7, h_step2_clean, hb, hc, hf7]
        ring
  exact ⟨(h3 m).1, (h3 m).2.2⟩

/-- **Closed-Form Transversal Circumradius Product Law for All Consecutive Cassini-Fibonacci Antipodal 6-Sets**:
    For every `m : ℕ`, `distSq(Q_m, Q_{m+1}) * distSq(Q_{m+1}, Q_{m+2}) * distSq(Q_m, Q_{m+2}) =
    5 * F_{4m+1} * F_{4m+3} * F_{4m+5}` with `det2(Q_m, Q_{m+1}, Q_{m+2})^2 = 1`, proving
    `4 * R^2(S_m) = 5 * F_{4m+1} * F_{4m+3} * F_{4m+5}` (`2 * R^2 = 25, 5525, 1762645, 567454025, ...`). -/
theorem cassiniPt_consec_circumradius_closed_form (m : ℕ) :
    distSq (cassiniPt m) (cassiniPt (m + 1)) *
      distSq (cassiniPt (m + 1)) (cassiniPt (m + 2)) *
      distSq (cassiniPt m) (cassiniPt (m + 2)) =
        5 * fibZ (4 * m + 1) * fibZ (4 * m + 3) * fibZ (4 * m + 5) ∧
    (det2 (cassiniPt m) (cassiniPt (m + 1)) (cassiniPt (m + 2))) ^ 2 = 1 := by
  have h0 := cassiniPt_chord_fib_identities m
  have h1 := (cassiniPt_chord_fib_identities (m + 1)).1
  have hidx : 4 * (m + 1) + 1 = 4 * m + 5 := by omega
  rw [hidx] at h1
  have hdet := cassiniPt_consec_det2_eq_neg_one m
  constructor
  · rw [h0.1, h1, h0.2]; ring
  · rw [hdet]; rfl

theorem hyperbola_antipodal_distSq_factor {F : Type*} [Field F]
    (k t1 t2 s1 s2 : F) (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
    distSq (s1 * t1, s1 * (k / t1)) (s2 * t2, s2 * (k / t2)) * (t1 ^ 2 * t2 ^ 2) =
      (s1 * t1 - s2 * t2) ^ 2 * (t1 ^ 2 * t2 ^ 2 + k ^ 2) := by
  dsimp only [distSq]
  have h1 : (s1 * (k / t1) - s2 * (k / t2)) * (t1 * t2) = k * (s1 * t2 - s2 * t1) := by
    calc
      (s1 * (k / t1) - s2 * (k / t2)) * (t1 * t2)
        = s1 * ((k / t1) * t1) * t2 - s2 * ((k / t2) * t2) * t1 := by ring
      _ = s1 * k * t2 - s2 * k * t1 := by rw [div_mul_cancel₀ k ht1, div_mul_cancel₀ k ht2]
      _ = k * (s1 * t2 - s2 * t1) := by ring
  calc
    ((s1 * t1 - s2 * t2) ^ 2 + (s1 * (k / t1) - s2 * (k / t2)) ^ 2) * (t1 ^ 2 * t2 ^ 2)
      = (s1 * t1 - s2 * t2) ^ 2 * (t1 ^ 2 * t2 ^ 2) +
        ((s1 * (k / t1) - s2 * (k / t2)) * (t1 * t2)) ^ 2 := by ring
    _ = (s1 * t1 - s2 * t2) ^ 2 * (t1 ^ 2 * t2 ^ 2) + (k * (s1 * t2 - s2 * t1)) ^ 2 := by rw [h1]
    _ = (s1 * t1 - s2 * t2) ^ 2 * (t1 ^ 2 * t2 ^ 2 + k ^ 2) := by
      rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> ring

theorem hyperbola_antipodal_det2_sq_factor {F : Type*} [Field F]
    (k t1 t2 t3 s1 s2 s3 : F) (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) (ht3 : t3 ≠ 0)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1) :
    (det2 (s1 * t1, s1 * (k / t1)) (s2 * t2, s2 * (k / t2)) (s3 * t3, s3 * (k / t3))) ^ 2 *
        (t1 ^ 2 * t2 ^ 2 * t3 ^ 2) =
      k ^ 2 * (s1 * t1 - s2 * t2) ^ 2 * (s2 * t2 - s3 * t3) ^ 2 * (s3 * t3 - s1 * t1) ^ 2 := by
  dsimp only [det2]
  have hd :
      ((s2 * t2 - s1 * t1) * (s3 * (k / t3) - s1 * (k / t1)) -
        (s2 * (k / t2) - s1 * (k / t1)) * (s3 * t3 - s1 * t1)) * (t1 * t2 * t3) =
      k * ((s2 * t2 - s1 * t1) * t2 * (s3 * t1 - s1 * t3) -
           (s2 * t1 - s1 * t2) * t3 * (s3 * t3 - s1 * t1)) := by
    calc
      ((s2 * t2 - s1 * t1) * (s3 * (k / t3) - s1 * (k / t1)) -
        (s2 * (k / t2) - s1 * (k / t1)) * (s3 * t3 - s1 * t1)) * (t1 * t2 * t3)
        = (s2 * t2 - s1 * t1) * t2 * (s3 * ((k / t3) * t3) * t1 - s1 * ((k / t1) * t1) * t3) -
          (s2 * ((k / t2) * t2) * t1 - s1 * ((k / t1) * t1) * t2) * t3 * (s3 * t3 - s1 * t1) := by ring
      _ = (s2 * t2 - s1 * t1) * t2 * (s3 * k * t1 - s1 * k * t3) -
          (s2 * k * t1 - s1 * k * t2) * t3 * (s3 * t3 - s1 * t1) := by
          rw [div_mul_cancel₀ k ht1, div_mul_cancel₀ k ht2, div_mul_cancel₀ k ht3]
      _ = k * ((s2 * t2 - s1 * t1) * t2 * (s3 * t1 - s1 * t3) -
               (s2 * t1 - s1 * t2) * t3 * (s3 * t3 - s1 * t1)) := by ring
  calc
    ((s2 * t2 - s1 * t1) * (s3 * (k / t3) - s1 * (k / t1)) -
      (s2 * (k / t2) - s1 * (k / t1)) * (s3 * t3 - s1 * t1)) ^ 2 * (t1 ^ 2 * t2 ^ 2 * t3 ^ 2)
      = (((s2 * t2 - s1 * t1) * (s3 * (k / t3) - s1 * (k / t1)) -
          (s2 * (k / t2) - s1 * (k / t1)) * (s3 * t3 - s1 * t1)) * (t1 * t2 * t3)) ^ 2 := by ring
    _ = (k * ((s2 * t2 - s1 * t1) * t2 * (s3 * t1 - s1 * t3) -
              (s2 * t1 - s1 * t2) * t3 * (s3 * t3 - s1 * t1))) ^ 2 := by rw [hd]
    _ = k ^ 2 * (s1 * t1 - s2 * t2) ^ 2 * (s2 * t2 - s3 * t3) ^ 2 * (s3 * t3 - s1 * t1) ^ 2 := by
      rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;> ring

theorem universal_rectangular_hyperbola_isocircumradial {F : Type*} [Field F]
    (k t1 t2 t3 s1 s2 s3 : F)
    (h4_ne : (4 : F) ≠ 0) (hk : k ≠ 0) (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) (ht3 : t3 ≠ 0)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1)
    (hdet : det2 (s1 * t1, s1 * (k / t1)) (s2 * t2, s2 * (k / t2)) (s3 * t3, s3 * (k / t3)) ≠ 0) :
    let p1 : F × F := (s1 * t1, s1 * (k / t1))
    let p2 : F × F := (s2 * t2, s2 * (k / t2))
    let p3 : F × F := (s3 * t3, s3 * (k / t3))
    (distSq p1 p2 * distSq p2 p3 * distSq p3 p1) / (4 * (det2 p1 p2 p3) ^ 2) =
      ((t1 ^ 2 * t2 ^ 2 + k ^ 2) * (t2 ^ 2 * t3 ^ 2 + k ^ 2) * (t3 ^ 2 * t1 ^ 2 + k ^ 2)) /
        (4 * k ^ 2 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2) := by
  intro p1 p2 p3
  have hd2_ne : 4 * (det2 p1 p2 p3) ^ 2 ≠ 0 := mul_ne_zero h4_ne (pow_ne_zero 2 hdet)
  have hden_ne : 4 * k ^ 2 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4_ne (pow_ne_zero 2 hk)) (pow_ne_zero 2 ht1)) (pow_ne_zero 2 ht2)) (pow_ne_zero 2 ht3)
  have ht_all : t1 ^ 2 * t2 ^ 2 * t3 ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ht1) (pow_ne_zero 2 ht2)) (pow_ne_zero 2 ht3)
  rw [div_eq_div_iff hd2_ne hden_ne]
  have h12 := hyperbola_antipodal_distSq_factor k t1 t2 s1 s2 ht1 ht2 hs1 hs2
  have h23 := hyperbola_antipodal_distSq_factor k t2 t3 s2 s3 ht2 ht3 hs2 hs3
  have h31 := hyperbola_antipodal_distSq_factor k t3 t1 s3 s1 ht3 ht1 hs3 hs1
  have harea := hyperbola_antipodal_det2_sq_factor k t1 t2 t3 s1 s2 s3 ht1 ht2 ht3 hs1 hs2 hs3
  apply mul_right_cancel₀ ht_all
  calc
    distSq p1 p2 * distSq p2 p3 * distSq p3 p1 * (4 * k ^ 2 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2) *
        (t1 ^ 2 * t2 ^ 2 * t3 ^ 2)
      = 4 * k ^ 2 *
        (distSq p1 p2 * (t1 ^ 2 * t2 ^ 2)) *
        (distSq p2 p3 * (t2 ^ 2 * t3 ^ 2)) *
        (distSq p3 p1 * (t3 ^ 2 * t1 ^ 2)) := by ring
    _ = 4 * k ^ 2 *
        ((s1 * t1 - s2 * t2) ^ 2 * (t1 ^ 2 * t2 ^ 2 + k ^ 2)) *
        ((s2 * t2 - s3 * t3) ^ 2 * (t2 ^ 2 * t3 ^ 2 + k ^ 2)) *
        ((s3 * t3 - s1 * t1) ^ 2 * (t3 ^ 2 * t1 ^ 2 + k ^ 2)) := by
        dsimp only [p1, p2, p3]; rw [h12, h23, h31]
    _ = 4 * (k ^ 2 * (s1 * t1 - s2 * t2) ^ 2 * (s2 * t2 - s3 * t3) ^ 2 * (s3 * t3 - s1 * t1) ^ 2) *
        ((t1 ^ 2 * t2 ^ 2 + k ^ 2) * (t2 ^ 2 * t3 ^ 2 + k ^ 2) * (t3 ^ 2 * t1 ^ 2 + k ^ 2)) := by ring
    _ = 4 * ((det2 p1 p2 p3) ^ 2 * (t1 ^ 2 * t2 ^ 2 * t3 ^ 2)) *
        ((t1 ^ 2 * t2 ^ 2 + k ^ 2) * (t2 ^ 2 * t3 ^ 2 + k ^ 2) * (t3 ^ 2 * t1 ^ 2 + k ^ 2)) := by
        dsimp only [p1, p2, p3]; rw [← harea]
    _ = (t1 ^ 2 * t2 ^ 2 + k ^ 2) * (t2 ^ 2 * t3 ^ 2 + k ^ 2) * (t3 ^ 2 * t1 ^ 2 + k ^ 2) *
        (4 * (det2 p1 p2 p3) ^ 2) * (t1 ^ 2 * t2 ^ 2 * t3 ^ 2) := by ring

theorem cassini_orthogonal_similarity_reduction {R : Type*} [CommRing R]
    (s5 u v : R) (hs5 : s5 ^ 2 = 5) :
    let X := 2 * u - (1 + s5) * v
    let Y := (1 + s5) * u + 2 * v
    X ^ 2 + Y ^ 2 = (10 + 2 * s5) * (u ^ 2 + v ^ 2) ∧
    X ^ 2 + X * Y - Y ^ 2 = -s5 * (10 + 2 * s5) * u * v := by
  intro X Y
  constructor
  · calc
      X ^ 2 + Y ^ 2
        = (5 + 2 * s5 + s5 ^ 2) * (u ^ 2 + v ^ 2) := by dsimp only [X, Y]; ring
      _ = (10 + 2 * s5) * (u ^ 2 + v ^ 2) := by rw [hs5]; ring
  · calc
      X ^ 2 + X * Y - Y ^ 2
        = (5 - s5 ^ 2) * (u ^ 2 - v ^ 2) - (5 + 10 * s5 + s5 ^ 2) * u * v := by
          dsimp only [X, Y]; ring
      _ = (5 - 5) * (u ^ 2 - v ^ 2) - (5 + 10 * s5 + 5) * u * v := by rw [hs5]
      _ = -(10 * s5 + 2 * 5) * u * v := by ring
      _ = -(10 * s5 + 2 * s5 ^ 2) * u * v := by rw [← hs5]
      _ = -s5 * (10 + 2 * s5) * u * v := by ring

end Erdos827UniversalHyperbola
