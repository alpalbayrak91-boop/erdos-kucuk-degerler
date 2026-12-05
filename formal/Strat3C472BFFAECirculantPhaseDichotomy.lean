import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

set_option warningAsError true

namespace Strat3C472BFFAECirculantDichotomy

open Polynomial Finset BigOperators Matrix

/-- A vector `c : Fin n → ℤ` is Rademacher if every entry is in `{-1, +1}`. -/
def IsRademacher {n : ℕ} (c : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, c i = 1 ∨ c i = -1

/-- The `n × n` integer circulant matrix with first row `c`: `C_{i,j} = c_{(j - i) mod n}`. -/
def circulantMat {n : ℕ} (c : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    c ⟨(j.val + n - i.val) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩

/-- Map a Boolean vector `b : Fin n → Bool` to a Rademacher vector in `{-1, +1}^n`. -/
def boolToRademacher {n : ℕ} (b : Fin n → Bool) : Fin n → ℤ :=
  fun k => if b k then 1 else -1

lemma boolToRademacher_isRademacher {n : ℕ} (b : Fin n → Bool) :
    IsRademacher (boolToRademacher b) := by
  intro i
  unfold boolToRademacher
  cases b i <;> simp

/-- Computable exact count `S_circ_det(n)`: number of `n × n` Rademacher circulant matrices
    with integer determinant `0` (OEIS A144926). -/
def S_circ_det (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Bool)).filter
    (fun b => (circulantMat (boolToRademacher b)).det = 0)).card

/-- The associated rational polynomial `f_c(X) = ∑_{k=0}^{n-1} c_k X^k ∈ ℚ[X]`. -/
noncomputable def circPolyQ {n : ℕ} (c : Fin n → ℤ) : ℚ[X] :=
  ∑ k : Fin n, C (c k : ℚ) * X ^ (k : ℕ)

/-- Predicate over any field `K`: `c` has a vanishing DFT eigenvalue at some `n`-th root of unity. -/
def HasZeroCirculantEigenvalue (K : Type*) [Field K] {n : ℕ} (c : Fin n → ℤ) : Prop :=
  ∃ ω : K, ω ^ n = 1 ∧ ∑ k : Fin n, (c k : K) * ω ^ (k : ℕ) = 0

/-- Parity obstruction: the sum of an odd number of `{-1, +1}` entries is nonzero. -/
theorem sum_rademacher_odd_ne_zero {n : ℕ} (hodd : Odd n) {c : Fin n → ℤ}
    (hc : IsRademacher c) : (∑ i : Fin n, c i) ≠ 0 := by
  have hsum_mod : ∀ s : Finset (Fin n), (∑ i ∈ s, c i) % 2 = (s.card : ℤ) % 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      simp only [ha, not_false_eq_true, Finset.card_insert_of_notMem, Nat.cast_add, Nat.cast_one]
      rcases hc a with h | h <;> rw [h] <;> omega
  intro hzero
  have hmod := hsum_mod Finset.univ
  rw [hzero, Finset.card_univ, Fintype.card_fin] at hmod
  rcases hodd with ⟨m, rfl⟩
  omega

/-- Trivial eigenvalue `λ_0 = f_c(1)` is nonzero over any `CharZero` field `K` for odd `n`. -/
theorem rademacher_trivial_eigenvalue_ne_zero (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hodd : Odd n) {c : Fin n → ℤ} (hc : IsRademacher c) :
    (∑ k : Fin n, (c k : K) * (1 : K) ^ (k : ℕ)) ≠ 0 := by
  have hsum : (∑ k : Fin n, (c k : K) * (1 : K) ^ (k : ℕ)) = ((∑ k : Fin n, c k : ℤ) : K) := by
    simp
  rw [hsum]
  exact_mod_cast sum_rademacher_odd_ne_zero hodd hc

lemma coeff_finset_sum_rat {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  change (Polynomial.lcoeff ℚ k) (∑ i ∈ s, f i) = ∑ i ∈ s, (Polynomial.lcoeff ℚ k) (f i)
  exact map_sum (Polynomial.lcoeff ℚ k) f s

lemma circPolyQ_coeff {n : ℕ} (c : Fin n → ℤ) (k : ℕ) :
    (circPolyQ c).coeff k = if h : k < n then (c ⟨k, h⟩ : ℚ) else 0 := by
  unfold circPolyQ
  rw [coeff_finset_sum_rat]
  by_cases h : k < n
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp [Polynomial.coeff_X_pow]
    · intro b _ hb
      have hne : (b : ℕ) ≠ k := fun heq => hb (Fin.ext heq)
      simp [Polynomial.coeff_X_pow, hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [h, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro b _
    have hne : (b : ℕ) ≠ k := fun heq => h (heq ▸ b.isLt)
    simp [Polynomial.coeff_X_pow, hne.symm]

lemma circPolyQ_natDegree_le {p : ℕ} (hp : 0 < p) (c : Fin p → ℤ) :
    (circPolyQ c).natDegree ≤ p - 1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [circPolyQ_coeff]
  have hnotlt : ¬ k < p := by omega
  simp [hnotlt]

lemma aeval_circPolyQ_eq_dft (K : Type*) [Field K] [CharZero K] {n : ℕ} (c : Fin n → ℤ) (ω : K) :
    Polynomial.aeval ω (circPolyQ c) = ∑ k : Fin n, (c k : K) * ω ^ (k : ℕ) := by
  unfold circPolyQ
  simp [map_sum]

/-- If `Φ_p(X) ∣ f_c(X)` in `ℚ[X]`, then `c` is constant. -/
theorem cyclotomic_dvd_circPolyQ_implies_const {p : ℕ} (hp : Nat.Prime p) (c : Fin p → ℤ)
    (hdvd : Polynomial.cyclotomic p ℚ ∣ circPolyQ c) :
    ∀ k : Fin p, c k = c ⟨0, hp.pos⟩ := by
  rcases hdvd with ⟨q, hq⟩
  by_cases hq0 : q = 0
  · subst hq0
    simp only [mul_zero] at hq
    intro k
    have hk := congrArg (fun P => P.coeff k.val) hq
    have h0 := congrArg (fun P => P.coeff 0) hq
    rw [circPolyQ_coeff, Polynomial.coeff_zero] at hk h0
    simp only [k.isLt, hp.pos, ↓reduceDIte] at hk h0
    have hck : c k = 0 := Int.cast_injective (α := ℚ) (by simpa using hk)
    have hc0 : c ⟨0, hp.pos⟩ = 0 := Int.cast_injective (α := ℚ) (by simpa using h0)
    rw [hck, hc0]
  · have hmonic : (Polynomial.cyclotomic p ℚ).Monic := Polynomial.cyclotomic.monic p ℚ
    have hcyc_ne : Polynomial.cyclotomic p ℚ ≠ 0 := hmonic.ne_zero
    have hdeg_mul : (circPolyQ c).natDegree =
        (Polynomial.cyclotomic p ℚ).natDegree + q.natDegree := by
      rw [hq, Polynomial.natDegree_mul hcyc_ne hq0]
    have hdeg_cyc : (Polynomial.cyclotomic p ℚ).natDegree = p - 1 := by
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
    have hdeg_le : (circPolyQ c).natDegree ≤ p - 1 := circPolyQ_natDegree_le hp.pos c
    have hdeg_q : q.natDegree = 0 := by omega
    have hq_const : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_q
    have hcyc_prime : Polynomial.cyclotomic p ℚ = ∑ i ∈ Finset.range p, (X : ℚ[X]) ^ i := by
      have : Fact (Nat.Prime p) := ⟨hp⟩
      exact Polynomial.cyclotomic_prime ℚ p
    have hcoeff_all : ∀ k : Fin p, (c k : ℚ) = q.coeff 0 := by
      intro k
      have hk := congrArg (fun P => P.coeff k.val) hq
      rw [circPolyQ_coeff] at hk
      simp only [k.isLt, ↓reduceDIte] at hk
      rw [hq_const, hcyc_prime, Polynomial.coeff_mul_C, coeff_finset_sum_rat] at hk
      have hsum_coeff : (∑ i ∈ Finset.range p, ((X : ℚ[X]) ^ i).coeff k.val) = 1 := by
        rw [Finset.sum_eq_single k.val]
        · simp [Polynomial.coeff_X_pow]
        · intro b _ hb
          simp [Polynomial.coeff_X_pow, hb.symm]
        · intro hmem
          exact absurd (Finset.mem_range.mpr k.isLt) hmem
      rw [hsum_coeff, one_mul] at hk
      exact hk
    intro k
    have h1 := hcoeff_all k
    have h0 := hcoeff_all ⟨0, hp.pos⟩
    exact Int.cast_injective (α := ℚ) (h1.trans h0.symm)

lemma aeval_cyclotomic_eq_zero_of_pow_eq_one (K : Type*) [Field K] [CharZero K]
    {p : ℕ} (hp : Nat.Prime p) {ω : K} (hpow : ω ^ p = 1) (hne : ω ≠ 1) :
    Polynomial.aeval ω (Polynomial.cyclotomic p ℚ) = 0 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rw [Polynomial.cyclotomic_prime ℚ p]
  simp only [map_sum, map_pow, aeval_X]
  have hgeom : (ω - 1) * ∑ i ∈ Finset.range p, ω ^ i = ω ^ p - 1 := by
    simpa [mul_comm] using geom_sum_mul ω p
  have hzero : (ω - 1) * ∑ i ∈ Finset.range p, ω ^ i = 0 := by
    rw [hgeom, hpow, sub_self]
  have hsub_ne : ω - 1 ≠ 0 := sub_ne_zero.mpr hne
  exact (mul_eq_zero.mp hzero).resolve_left hsub_ne

lemma pow_mod_eq_of_pow_eq_one {K : Type*} [Field K] {ω : K} {n : ℕ}
    (hpow : ω ^ n = 1) (a : ℕ) : ω ^ (a % n) = ω ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a n]
  rw [pow_add, pow_mul, hpow, one_pow, one_mul]

/-- Cyclic shift bijection on `Fin n`: `k ↦ (i + k) mod n`. -/
def finShiftEquiv {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n ≃ Fin n where
  toFun k := ⟨(i.val + k.val) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(j.val + n - i.val) % n, Nat.mod_lt _ hn⟩
  left_inv k := by
    ext
    dsimp
    have hk := k.isLt
    have hi := i.isLt
    by_cases h : i.val + k.val < n
    · rw [Nat.mod_eq_of_lt h]
      have hsub : i.val + k.val + n - i.val = k.val + n := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · have hlt : i.val + k.val - n < n := by omega
      have hmod : (i.val + k.val) % n = i.val + k.val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt]
      rw [hmod]
      have hsub : i.val + k.val - n + n - i.val = k.val := by omega
      rw [hsub, Nat.mod_eq_of_lt hk]
  right_inv j := by
    ext
    dsimp
    have hj := j.isLt
    have hi := i.isLt
    by_cases h : j.val < i.val
    · have hlt : j.val + n - i.val < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hadd : i.val + (j.val + n - i.val) = j.val + n := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have hsub : j.val + n - i.val = (j.val - i.val) + n := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - i.val < n)]
      have hadd : i.val + (j.val - i.val) = j.val := by omega
      rw [hadd, Nat.mod_eq_of_lt hj]

/-- Direct eigenvector witness: any vanishing `n`-th root of unity eigenvalue forces `det = 0`. -/
theorem circulantMat_det_eq_zero_of_hasZeroEigenvalue (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) (c : Fin n → ℤ) (h : HasZeroCirculantEigenvalue K c) :
    (circulantMat c).det = 0 := by
  let C : Matrix (Fin n) (Fin n) K := (circulantMat c).map (Int.cast : ℤ → K)
  have hdet_iff : (circulantMat c).det = 0 ↔ C.det = 0 := by
    have hmap : C.det = ((circulantMat c).det : K) := by
      have hring := (RingHom.map_det (Int.castRingHom K) (circulantMat c)).symm
      simpa [C, RingHom.mapMatrix_apply] using hring
    rw [hmap, Int.cast_eq_zero]
  rw [hdet_iff, ← Matrix.exists_mulVec_eq_zero_iff]
  rcases h with ⟨ω, hpow, hzero⟩
  let v : Fin n → K := fun j => ω ^ (j : ℕ)
  refine ⟨v, ?_, ?_⟩
  · intro hv
    have h0 : v ⟨0, hn⟩ = 0 := congrFun hv ⟨0, hn⟩
    simp [v] at h0
  · ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, C, Matrix.map_apply,
      circulantMat, Matrix.of_apply, v]
    refine (Equiv.sum_comp (finShiftEquiv hn i) _).symm.trans ?_
    have hpull : (∑ k : Fin n,
        (c ⟨(((finShiftEquiv hn i k).val + n - i.val) % n),
          Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩ : K) *
          ω ^ (finShiftEquiv hn i k).val) =
        ω ^ (i : ℕ) * ∑ k : Fin n, (c k : K) * ω ^ (k : ℕ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hinv_k : (⟨(((finShiftEquiv hn i k).val + n - i.val) % n),
          Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩ : Fin n) = k := by
        have h := (finShiftEquiv hn i).left_inv k
        simpa [finShiftEquiv] using h
      rw [hinv_k]
      dsimp [finShiftEquiv]
      rw [pow_mod_eq_of_pow_eq_one hpow, pow_add]
      ring
    rw [hpull, hzero, mul_zero]

/-- Bridge Theorem via DFT Inversion:
    Over any char-0 field `K` with a primitive `n`-th root of unity `ζ`,
    `(circulantMat c).det = 0 ↔ HasZeroCirculantEigenvalue K c`. -/
theorem circulantMat_det_eq_zero_iff_hasZeroEigenvalue (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) (c : Fin n → ℤ) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (circulantMat c).det = 0 ↔ HasZeroCirculantEigenvalue K c := by
  constructor
  · intro hdet0
    let C : Matrix (Fin n) (Fin n) K := (circulantMat c).map (Int.cast : ℤ → K)
    have hCdet : C.det = 0 := by
      have hmap : C.det = ((circulantMat c).det : K) := by
        have hring := (RingHom.map_det (Int.castRingHom K) (circulantMat c)).symm
        simpa [C, RingHom.mapMatrix_apply] using hring
      rw [hmap, hdet0, Int.cast_zero]
    rcases (Matrix.exists_mulVec_eq_zero_iff.mpr hCdet) with ⟨v, hv_ne, hv_zero⟩
    have hex_l : ∃ l : Fin n, v l ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv_ne (funext hall)
    rcases hex_l with ⟨l, hvl⟩
    have hζ_ne : ζ ≠ 0 := hζ.ne_zero hn.ne'
    have hζinv_pow : ζ⁻¹ ^ n = 1 := by
      rw [inv_pow, hζ.pow_eq_one, inv_one]
    let vhat : Fin n → K := fun m => ∑ j : Fin n, v j * (ζ⁻¹) ^ (j.val * m.val)
    have hinv : (∑ m : Fin n, vhat m * ζ ^ (l.val * m.val)) = (n : K) * v l := by
      dsimp [vhat]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin n,
          (∑ m : Fin n, v j * (ζ⁻¹) ^ (j.val * m.val) * ζ ^ (l.val * m.val)) =
          if j = l then (n : K) * v l else 0 := by
        intro j
        have hpull : (∑ m : Fin n, v j * (ζ⁻¹) ^ (j.val * m.val) * ζ ^ (l.val * m.val)) =
            v j * ∑ m : Fin n, ((ζ⁻¹) ^ j.val * ζ ^ l.val) ^ m.val := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          rw [mul_assoc, mul_pow, ← pow_mul, ← pow_mul]
        rw [hpull]
        by_cases hjl : j = l
        · subst hjl
          simp only [↓reduceIte]
          have hone : (ζ⁻¹) ^ j.val * ζ ^ j.val = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hζ_ne, one_pow]
          rw [hone]
          simp [mul_comm]
        · simp only [hjl, ↓reduceIte]
          let u : K := (ζ⁻¹) ^ j.val * ζ ^ l.val
          have hu_pow : u ^ n = 1 := by
            dsimp [u]
            rw [mul_pow, ← pow_mul, mul_comm j.val n, pow_mul, hζinv_pow, one_pow,
              ← pow_mul, mul_comm l.val n, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
          have hu_ne : u ≠ 1 := by
            intro hu1
            have heq : ζ ^ l.val = ζ ^ j.val := by
              have hmul := congrArg (fun x => ζ ^ j.val * x) hu1
              dsimp [u] at hmul
              rw [mul_one, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ_ne, one_pow, one_mul] at hmul
              exact hmul
            exact hjl (Fin.ext (hζ.injOn_pow
              (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr l.isLt))
              heq.symm))
          have hsum0 : (∑ m : Fin n, u ^ m.val) = 0 := by
            rw [Fin.sum_univ_eq_sum_range (fun m => u ^ m) n]
            have hgeom : (u - 1) * ∑ m ∈ Finset.range n, u ^ m = u ^ n - 1 := by
              simpa [mul_comm] using geom_sum_mul u n
            rw [hu_pow, sub_self] at hgeom
            exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hu_ne)
          rw [hsum0, mul_zero]
      simp_rw [hterm]
      simp
    have hex_m : ∃ m : Fin n, vhat m ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : (n : K) * v l = 0 := by
        rw [← hinv]
        apply Finset.sum_eq_zero
        intro m _
        rw [hall m, zero_mul]
      have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      exact (mul_ne_zero hn0 hvl) hzero
    rcases hex_m with ⟨m, hm_ne⟩
    have hdft_zero : (∑ i : Fin n, (C.mulVec v) i * (ζ⁻¹) ^ (i.val * m.val)) = 0 := by
      rw [hv_zero]
      simp
    have hdft_factor : (∑ i : Fin n, (C.mulVec v) i * (ζ⁻¹) ^ (i.val * m.val)) =
        (∑ k : Fin n, (c k : K) * (ζ ^ (m : ℕ)) ^ (k : ℕ)) * vhat m := by
      have hstep1 : (∑ i : Fin n, (C.mulVec v) i * (ζ⁻¹) ^ (i.val * m.val)) =
          ∑ i : Fin n, ∑ k : Fin n,
            (c k : K) * v (finShiftEquiv hn i k) * (ζ⁻¹) ^ (i.val * m.val) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Matrix.mulVec, dotProduct, C, Matrix.map_apply, circulantMat, Matrix.of_apply]
        rw [Finset.sum_mul]
        refine (Equiv.sum_comp (finShiftEquiv hn i) _).symm.trans ?_
        apply Finset.sum_congr rfl
        intro k _
        have hinv_k : (⟨(((finShiftEquiv hn i k).val + n - i.val) % n),
            Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩ : Fin n) = k := by
          have h := (finShiftEquiv hn i).left_inv k
          simpa [finShiftEquiv] using h
        rw [hinv_k]
      rw [hstep1, Finset.sum_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [vhat]
      have hlhs : (∑ i : Fin n, (c k : K) * v (finShiftEquiv hn i k) * (ζ⁻¹) ^ (i.val * m.val)) =
          (c k : K) * ∑ i : Fin n, v (finShiftEquiv hn i k) * (ζ⁻¹) ^ (i.val * m.val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hlhs, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Eq.trans ?_ (Equiv.sum_comp (finShiftEquiv hn k)
        (fun j : Fin n => (ζ ^ (m : ℕ)) ^ (k : ℕ) * (v j * (ζ⁻¹) ^ (j.val * m.val))))
      apply Finset.sum_congr rfl
      intro i _
      have hshift_comm : finShiftEquiv hn i k = finShiftEquiv hn k i := by
        ext; dsimp [finShiftEquiv]; rw [Nat.add_comm]
      rw [hshift_comm]
      have hpow_rel : (ζ⁻¹) ^ (i.val * m.val) =
          (ζ ^ (m : ℕ)) ^ (k : ℕ) * (ζ⁻¹) ^ ((finShiftEquiv hn k i).val * m.val) := by
        have hmod : (ζ⁻¹) ^ ((finShiftEquiv hn k i).val * m.val) =
            (ζ⁻¹) ^ ((k.val + i.val) * m.val) := by
          dsimp [finShiftEquiv]
          rw [pow_mul, pow_mul, pow_mod_eq_of_pow_eq_one hζinv_pow]
        rw [hmod, add_mul, pow_add, ← pow_mul, mul_comm m.val k.val, ← mul_assoc,
          ← mul_pow, mul_inv_cancel₀ hζ_ne, one_pow, one_mul]
      rw [hpow_rel]
      ring
    rw [hdft_factor] at hdft_zero
    have hlam_zero : (∑ k : Fin n, (c k : K) * (ζ ^ (m : ℕ)) ^ (k : ℕ)) = 0 :=
      (mul_eq_zero.mp hdft_zero).resolve_right hm_ne
    refine ⟨ζ ^ (m : ℕ), ?_, hlam_zero⟩
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · exact circulantMat_det_eq_zero_of_hasZeroEigenvalue K hn c

/-- Existence of a primitive `p`-th root of unity in an algebraically closed char-0 field. -/
lemma exists_primitiveRoot_prime (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    {p : ℕ} (hp : Nat.Prime p) : ∃ ζ : K, IsPrimitiveRoot ζ p := by
  have hdeg : ((Polynomial.cyclotomic p ℚ).map (algebraMap ℚ K)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ K).injective]
    rw [Polynomial.degree_cyclotomic, Nat.totient_prime hp]
    have h1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    exact_mod_cast (by omega : p - 1 ≠ 0)
  rcases IsAlgClosed.exists_root _ hdeg with ⟨ζ, hζ_root⟩
  refine ⟨ζ, ?_⟩
  have haeval : Polynomial.aeval ζ (Polynomial.cyclotomic p ℚ) = 0 := by
    simpa [Polynomial.IsRoot.def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hζ_root
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hsum : ∑ i ∈ Finset.range p, ζ ^ i = 0 := by
    rw [Polynomial.cyclotomic_prime ℚ p] at haeval
    simpa [map_sum, map_pow, aeval_X] using haeval
  have hpow : ζ ^ p = 1 := by
    have hgeom : (ζ - 1) * ∑ i ∈ Finset.range p, ζ ^ i = ζ ^ p - 1 := by
      simpa [mul_comm] using geom_sum_mul ζ p
    rw [hsum, mul_zero] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  have hne1 : ζ ≠ 1 := by
    intro h1
    rw [h1] at hsum
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    exact hp0 hsum
  exact (IsPrimitiveRoot.iff_def ζ p).mpr ⟨hpow, fun l hl => by
    have hdvd : orderOf ζ ∣ p := orderOf_dvd_of_pow_eq_one hpow
    rcases (Nat.dvd_prime hp).mp hdvd with hord1 | hordp
    · exfalso; exact hne1 (orderOf_eq_one_iff.mp hord1)
    · rw [← hordp]; exact orderOf_dvd_of_pow_eq_one hl⟩

/-- Universal Determinant Characterization for odd primes. -/
theorem circulantMat_det_eq_zero_iff_const {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    {c : Fin p → ℤ} (hc : IsRademacher c) :
    (circulantMat c).det = 0 ↔ (c = fun _ => 1) ∨ (c = fun _ => -1) := by
  let K := AlgebraicClosure ℚ
  rcases exists_primitiveRoot_prime K hp with ⟨ζ, hζ⟩
  rw [circulantMat_det_eq_zero_iff_hasZeroEigenvalue K hp.pos c hζ]
  constructor
  · rintro ⟨ω, hpow, hzero⟩
    have hne1 : ω ≠ 1 := by
      intro h1; subst h1
      exact rademacher_trivial_eigenvalue_ne_zero K hodd hc hzero
    have haeval_cyc : Polynomial.aeval ω (Polynomial.cyclotomic p ℚ) = 0 :=
      aeval_cyclotomic_eq_zero_of_pow_eq_one K hp hpow hne1
    have hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
      Polynomial.cyclotomic.irreducible_rat hp.pos
    have hmonic : (Polynomial.cyclotomic p ℚ).Monic :=
      Polynomial.cyclotomic.monic p ℚ
    have hminpoly : minpoly ℚ ω = Polynomial.cyclotomic p ℚ :=
      (minpoly.eq_of_irreducible_of_monic hirr haeval_cyc hmonic).symm
    have haeval_f : Polynomial.aeval ω (circPolyQ c) = 0 := by
      rw [aeval_circPolyQ_eq_dft]; exact hzero
    have hdvd : Polynomial.cyclotomic p ℚ ∣ circPolyQ c := by
      rw [← hminpoly]; exact minpoly.dvd ℚ ω haeval_f
    have hconst : ∀ k : Fin p, c k = c ⟨0, hp.pos⟩ :=
      cyclotomic_dvd_circPolyQ_implies_const hp c hdvd
    rcases hc ⟨0, hp.pos⟩ with hpos | hneg
    · left; funext k; rw [hconst k, hpos]
    · right; funext k; rw [hconst k, hneg]
  · intro hconst
    have hpow : ζ ^ p = 1 := hζ.pow_eq_one
    have hne1 : ζ ≠ 1 := hζ.ne_one hp.one_lt
    have hgeom : (∑ k : Fin p, ζ ^ (k : ℕ)) = 0 := by
      have hcyc := aeval_cyclotomic_eq_zero_of_pow_eq_one K hp hpow hne1
      have : Fact (Nat.Prime p) := ⟨hp⟩
      rw [Polynomial.cyclotomic_prime ℚ p] at hcyc
      simp only [map_sum, map_pow, aeval_X] at hcyc
      rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) p]
      exact hcyc
    refine ⟨ζ, hpow, ?_⟩
    rcases hconst with rfl | rfl <;> simp [hgeom]

/-- Forward Direction (OEIS A144926 at odd primes): `S_circ_det p = 2` for every odd prime `p`. -/
theorem S_circ_det_prime_eq_two :
    ∀ p : ℕ, Nat.Prime p → Odd p → S_circ_det p = 2 := by
  intro p hp hodd
  unfold S_circ_det
  have hset :
      ((Finset.univ : Finset (Fin p → Bool)).filter
        (fun b => (circulantMat (boolToRademacher b)).det = 0)) =
      ({(fun _ : Fin p => true), (fun _ : Fin p => false)} : Finset (Fin p → Bool)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [circulantMat_det_eq_zero_iff_const hp hodd (boolToRademacher_isRademacher b)]
    constructor
    · rintro (hpos | hneg)
      · left
        funext k
        have hk := congrFun hpos k
        unfold boolToRademacher at hk
        cases hbk : b k
        · simp [hbk] at hk
        · rfl
      · right
        funext k
        have hk := congrFun hneg k
        unfold boolToRademacher at hk
        cases hbk : b k
        · rfl
        · simp [hbk] at hk
    · rintro (rfl | rfl)
      · left; funext k; rfl
      · right; funext k; rfl
  rw [hset, Finset.card_pair]
  intro heq
  have h0 := congrFun heq ⟨0, hp.pos⟩
  exact Bool.noConfusion h0

/-! ### NEW: Arithmetic Phase Transition Lower Bounds & Complete IFF Dichotomy -/

/-- Lift a `d`-bit vector to a `d`-periodic `n`-bit vector. -/
def periodicLift {d n : ℕ} (hd : 0 < d) (b : Fin d → Bool) : Fin n → Bool :=
  fun k => b ⟨k.val % d, Nat.mod_lt _ hd⟩

lemma periodicLift_injective {d n : ℕ} (hd : 0 < d) (hdn : d < n) :
    Function.Injective (periodicLift (n := n) hd) := by
  intro b₁ b₂ h
  funext j
  have hj : j.val < n := lt_trans j.isLt hdn
  have hk := congrFun h ⟨j.val, hj⟩
  simp only [periodicLift] at hk
  have hmod : (⟨j.val % d, Nat.mod_lt j.val hd⟩ : Fin d) = j := by
    ext; exact Nat.mod_eq_of_lt j.isLt
  rw [hmod] at hk
  exact hk

/-- Every `d`-periodic vector (for a proper divisor `d ∣ n`, `0 < d < n`) yields a singular
    circulant matrix because rows `0` and `d` are identical. -/
theorem circulantMat_periodicLift_det_eq_zero {d n : ℕ} (hd : 0 < d) (hdn : d < n)
    (hdvd : d ∣ n) (b : Fin d → Bool) :
    (circulantMat (boolToRademacher (periodicLift (n := n) hd b))).det = 0 := by
  have hn : 0 < n := lt_trans hd hdn
  let i₀ : Fin n := ⟨0, hn⟩
  let i₁ : Fin n := ⟨d, hdn⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    dsimp [i₀, i₁] at this
    omega
  apply Matrix.det_zero_of_row_eq hne
  funext j
  simp only [circulantMat, Matrix.of_apply, boolToRademacher, periodicLift, i₀, i₁]
  have hidx : (⟨((j.val + n - 0) % n) % d, Nat.mod_lt _ hd⟩ : Fin d) =
      ⟨((j.val + n - d) % n) % d, Nat.mod_lt _ hd⟩ := by
    ext
    dsimp
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd]
    rcases hdvd with ⟨q, hq⟩
    have h1 : (j.val + n) % d = j.val % d := by
      have : j.val + n = j.val + d * q := by omega
      rw [this, Nat.add_mul_mod_self_left]
    have h2 : (j.val + n - d) % d = j.val % d := by
      have hq_pos : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq
        omega
      have hmul : d * (q - 1) = d * q - d := Nat.mul_sub_one d q
      have hsub : j.val + n - d = j.val + d * (q - 1) := by omega
      rw [hsub, Nat.add_mul_mod_self_left]
    rw [h1, h2]
  simp only [hidx]
  rfl

/-- Universal Composite Lower Bound: for any proper divisor `d ∣ n` with `1 ≤ d < n`,
    `2 ^ d ≤ S_circ_det n`. -/
theorem S_circ_det_ge_two_pow_of_dvd {n d : ℕ} (hd : 1 ≤ d) (hdn : d < n) (hdvd : d ∣ n) :
    2 ^ d ≤ S_circ_det n := by
  have hdpos : 0 < d := by omega
  unfold S_circ_det
  let img : Finset (Fin n → Bool) :=
    (Finset.univ : Finset (Fin d → Bool)).image (periodicLift (n := n) hdpos)
  have hsub : img ⊆ (Finset.univ : Finset (Fin n → Bool)).filter
      (fun b => (circulantMat (boolToRademacher b)).det = 0) := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨b₀, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, circulantMat_periodicLift_det_eq_zero hdpos hdn hdvd b₀⟩
  have hcard : img.card = 2 ^ d := by
    rw [Finset.card_image_of_injective _ (periodicLift_injective hdpos hdn),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- Alternating-sign balanced subset map for even `n = 2m`: maps an `m`-subset `s` to a
    Rademacher vector whose `ω = -1` DFT eigenvalue vanishes identically. -/
def altBalancedBool {m : ℕ} (s : Finset (Fin (2 * m))) : Fin (2 * m) → Bool :=
  fun k => if k.val % 2 = 0 then decide (k ∈ s) else !(decide (k ∈ s))

lemma altBalancedBool_injective {m : ℕ} :
    Function.Injective (altBalancedBool (m := m)) := by
  intro s₁ s₂ h
  ext k
  have hk := congrFun h k
  unfold altBalancedBool at hk
  by_cases hpar : k.val % 2 = 0
  · simp only [hpar, ↓reduceIte] at hk
    simpa using congrArg (fun b => b = true) hk
  · simp only [hpar, ↓reduceIte] at hk
    have hk' : decide (k ∈ s₁) = decide (k ∈ s₂) := Bool.not_inj hk
    simpa using congrArg (fun b => b = true) hk'

lemma altBalancedBool_det_eq_zero {m : ℕ} (hm : 1 ≤ m) (s : Finset (Fin (2 * m)))
    (hcard : s.card = m) :
    (circulantMat (boolToRademacher (altBalancedBool s))).det = 0 := by
  have hn : 0 < 2 * m := by omega
  apply circulantMat_det_eq_zero_of_hasZeroEigenvalue ℚ hn
  refine ⟨(-1 : ℚ), ?_, ?_⟩
  · rw [pow_mul]; norm_num
  · have hterm : ∀ k : Fin (2 * m),
        ((boolToRademacher (altBalancedBool s) k : ℤ) : ℚ) * (-1 : ℚ) ^ (k : ℕ) =
        if k ∈ s then (1 : ℚ) else (-1 : ℚ) := by
      intro k
      unfold boolToRademacher altBalancedBool
      by_cases hpar : k.val % 2 = 0
      · have heven : Even (k : ℕ) := Nat.even_iff.mpr hpar
        rw [heven.neg_one_pow, mul_one]
        simp only [hpar, ↓reduceIte]
        by_cases hmem : k ∈ s <;> simp [hmem]
      · have hodd : Odd (k : ℕ) := Nat.odd_iff.mpr (by omega)
        rw [hodd.neg_one_pow]
        simp only [hpar, ↓reduceIte]
        by_cases hmem : k ∈ s <;> simp [hmem]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_one, mul_neg, mul_one]
    have hfilt1 : (Finset.univ.filter (fun k : Fin (2 * m) => k ∈ s)) = s := by
      ext k; simp
    have hfilt2 : (Finset.univ.filter (fun k : Fin (2 * m) => k ∉ s)).card = 2 * m - s.card := by
      have hcompl : Finset.univ.filter (fun k : Fin (2 * m) => k ∉ s) = sᶜ := by
        ext k; simp
      rw [hcompl, Finset.card_compl, Fintype.card_fin]
    rw [hfilt1, hfilt2, hcard]
    have hsub : 2 * m - m = m := by omega
    rw [hsub]
    ring

/-- Universal Even Central-Binomial Lower Bound (Spielman-Teng polynomial violation):
    For every `m ≥ 1`, `Nat.choose (2 * m) m ≤ S_circ_det (2 * m)`. -/
theorem S_circ_det_even_ge_choose {m : ℕ} (hm : 1 ≤ m) :
    Nat.choose (2 * m) m ≤ S_circ_det (2 * m) := by
  unfold S_circ_det
  let dom : Finset (Finset (Fin (2 * m))) := Finset.powersetCard m Finset.univ
  let img : Finset (Fin (2 * m) → Bool) := dom.image altBalancedBool
  have hsub : img ⊆ (Finset.univ : Finset (Fin (2 * m) → Bool)).filter
      (fun b => (circulantMat (boolToRademacher b)).det = 0) := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨s, hs, rfl⟩
    have hcard : s.card = m := (Finset.mem_powersetCard.mp hs).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, altBalancedBool_det_eq_zero hm s hcard⟩
  have hcard_img : img.card = Nat.choose (2 * m) m := by
    rw [Finset.card_image_of_injective _ altBalancedBool_injective]
    simp [dom, Finset.card_powersetCard, Fintype.card_fin]
  rw [← hcard_img]
  exact Finset.card_le_card hsub

lemma S_circ_det_zero : S_circ_det 0 = 0 := by
  unfold S_circ_det
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _
  simp [Matrix.det_isEmpty]

lemma S_circ_det_one : S_circ_det 1 = 0 := by
  unfold S_circ_det
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _
  simp only [circulantMat, Matrix.det_fin_one, Matrix.of_apply, boolToRademacher]
  cases b ⟨(↑(0 : Fin 1) + 1 - ↑(0 : Fin 1)) % 1, by omega⟩ <;> norm_num

lemma S_circ_det_two : S_circ_det 2 = 4 := by
  unfold S_circ_det
  have hfilt : ((Finset.univ : Finset (Fin 2 → Bool)).filter
      (fun b => (circulantMat (boolToRademacher b)).det = 0)) = Finset.univ := by
    rw [Finset.filter_eq_self]
    intro b _
    simp only [circulantMat, Matrix.det_fin_two, Matrix.of_apply, boolToRademacher,
      Fin.val_zero, Fin.val_one]
    have h00 : (⟨(0 + 2 - 0) % 2, by omega⟩ : Fin 2) = 0 := rfl
    have h10 : (⟨(1 + 2 - 0) % 2, by omega⟩ : Fin 2) = 1 := rfl
    simp only [h00, h10]
    cases b 0 <;> cases b 1 <;> norm_num
  rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

/-- MAIN COMPLETE DICHOTOMY THEOREM (OEIS A144926):
    For EVERY natural number `n : ℕ`, `S_circ_det n = 2 ↔ Nat.Prime n ∧ Odd n`. -/
theorem S_circ_det_eq_two_iff_odd_prime (n : ℕ) :
    S_circ_det n = 2 ↔ Nat.Prime n ∧ Odd n := by
  constructor
  · intro h2
    by_cases h0 : n = 0
    · subst h0; rw [S_circ_det_zero] at h2; omega
    by_cases h1 : n = 1
    · subst h1; rw [S_circ_det_one] at h2; omega
    by_cases h2n : n = 2
    · subst h2n; rw [S_circ_det_two] at h2; omega
    have hge3 : 3 ≤ n := by omega
    have hprime : Nat.Prime n := by
      by_contra hnotp
      have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
      have hmin_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (by
        intro heq
        exact hnotp (heq ▸ Nat.minFac_prime (by omega)))
      have hlb := S_circ_det_ge_two_pow_of_dvd (by omega : 1 ≤ n.minFac) hmin_lt (Nat.minFac_dvd n)
      have hpow : 4 ≤ 2 ^ n.minFac := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n.minFac := Nat.pow_le_pow_right (by omega) hmin_ge
      omega
    exact ⟨hprime, hprime.odd_of_ne_two h2n⟩
  · rintro ⟨hp, hodd⟩
    exact S_circ_det_prime_eq_two n hp hodd

#print axioms S_circ_det_prime_eq_two
#print axioms S_circ_det_ge_two_pow_of_dvd
#print axioms S_circ_det_even_ge_choose
#print axioms S_circ_det_eq_two_iff_odd_prime

end Strat3C472BFFAECirculantDichotomy
