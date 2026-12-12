/-
  Oeis20700SelfPowAdmissibleStructure.lean
  Pure-Init Lean 4.36.0 (--trust=0, -DwarningAsError=true, zero sorryAx, zero Classical.choice)
  Universal structural theorems for:
    - OEIS-20700-1DB13F-1 (S_selfpow)
    - OEIS-20700-1DB13F-2 (D_admissible)
    - Multi-base d_min(b) small-digit admissibility, Euler-(b >= 3) threshold dichotomy,
      and OEIS A113010 power-of-10 obstruction
-/

namespace Oeis20700Structure

/-- `IsBandPower b d k` holds when `d^k` lies in `[b^(d-1), b^d)` (unified for `d = 1` and `d >= 2`). -/
def IsBandPower (b d k : Nat) : Prop :=
  b ^ (d - 1) <= d ^ k /\ d ^ k < b ^ d

/-- `IsAdmissibleBase b d` holds when `d >= 1` and some `k : Nat` gives `d^k` in `[b^(d-1), b^d)`. -/
def IsAdmissibleBase (b d : Nat) : Prop :=
  1 <= d /\ Exists (fun k => IsBandPower b d k)

abbrev IsAdmissible10 (d : Nat) : Prop := IsAdmissibleBase 10 d

/-- Monotonicity of `Nat.pow` in the exponent for `1 <= a`. -/
theorem pow_le_pow_of_le {a m n : Nat} (ha : 1 <= a) (hmn : m <= n) : a ^ m <= a ^ n := by
  induction hmn with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    have hmul : a ^ k * 1 <= a ^ k * a := Nat.mul_le_mul_left (a ^ k) ha
    rw [Nat.mul_one] at hmul
    exact Nat.le_trans ih hmul

/-- Monotonicity of `Nat.pow` in the base: `a <= b -> a ^ k <= b ^ k`. -/
theorem pow_le_pow_left {a b : Nat} (hab : a <= b) : forall k : Nat, a ^ k <= b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (pow_le_pow_left hab k) hab

/-- Strict monotonicity of `Nat.pow` in the exponent for `2 <= b`. -/
theorem pow_lt_pow_of_lt {b m n : Nat} (hb : 2 <= b) (hmn : m < n) : b ^ m < b ^ n := by
  have hpos : 0 < b ^ m := Nat.pow_pos (by omega : 0 < b)
  have hstep : b ^ (m + 1) <= b ^ n := pow_le_pow_of_le (by omega : 1 <= b) hmn
  have hlt1 : b ^ m * 1 < b ^ m * b := Nat.mul_lt_mul_of_pos_left (by omega : 1 < b) hpos
  rw [Nat.mul_one] at hlt1
  exact Nat.lt_of_lt_of_le hlt1 hstep

theorem pow_pred_mul_self {b d : Nat} (hd1 : 1 <= d) : b ^ (d - 1) * b = b ^ d := by
  cases d with
  | zero => omega
  | succ _ => simp [Nat.pow_succ]

/-- Theorem 1a (Universal Base-b Exponent Uniqueness): For all `b >= 2` and `d >= b`, at most one `k` satisfies `IsBandPower b d k`. -/
theorem band_exp_unique_of_base_le {b d k1 k2 : Nat} (hb : 2 <= b) (hbd : b <= d)
    (h1 : IsBandPower b d k1) (h2 : IsBandPower b d k2) : k1 = k2 := by
  have hd1 : 1 <= d := by omega
  have no_lt : forall {x y : Nat}, IsBandPower b d x -> IsBandPower b d y -> x < y -> False := by
    intro x y hx hy hxy
    have hpow : d ^ (x + 1) <= d ^ y := pow_le_pow_of_le hd1 hxy
    have hmul : b ^ (d - 1) * b <= d ^ x * d := Nat.mul_le_mul hx.1 hbd
    rw [pow_pred_mul_self hd1] at hmul
    have hge : b ^ d <= d ^ y := Nat.le_trans hmul hpow
    exact Nat.not_le_of_gt hy.2 hge
  rcases Nat.lt_trichotomy k1 k2 with hlt | heq | hgt
  · exact False.elim (no_lt h1 h2 hlt)
  · exact heq
  · exact False.elim (no_lt h2 h1 hgt)

/-- Helper for finite bases `d in {6, 7, 8, 9}` in base 10: universal uniqueness over all `k : Nat`. -/
theorem band10_unique_six_to_nine {d k : Nat} (hd6 : 6 <= d) (hd9 : d <= 9)
    (hk : IsBandPower 10 d k) :
    (d = 6 /\ k = 7) \/ (d = 7 /\ k = 8) \/ (d = 8 /\ k = 8) \/ (d = 9 /\ k = 9) := by
  have hd_cases : d = 6 \/ d = 7 \/ d = 8 \/ d = 9 := by omega
  rcases hd_cases with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, by
      by_cases hle : k <= 6
      · have hup : 6 ^ k <= 6 ^ 6 := pow_le_pow_of_le (by decide) hle
        have : ¬ (10 ^ 5 <= 6 ^ 6) := by decide
        exact False.elim (this (Nat.le_trans hk.1 hup))
      · by_cases hge : 8 <= k
        · have hlo : 6 ^ 8 <= 6 ^ k := pow_le_pow_of_le (by decide) hge
          have : 10 ^ 6 <= 6 ^ 8 := by decide
          exact False.elim (Nat.not_le_of_gt hk.2 (Nat.le_trans this hlo))
        · omega⟩
  · exact Or.inr (Or.inl ⟨rfl, by
      by_cases hle : k <= 7
      · have hup : 7 ^ k <= 7 ^ 7 := pow_le_pow_of_le (by decide) hle
        have : ¬ (10 ^ 6 <= 7 ^ 7) := by decide
        exact False.elim (this (Nat.le_trans hk.1 hup))
      · by_cases hge : 9 <= k
        · have hlo : 7 ^ 9 <= 7 ^ k := pow_le_pow_of_le (by decide) hge
          have : 10 ^ 7 <= 7 ^ 9 := by decide
          exact False.elim (Nat.not_le_of_gt hk.2 (Nat.le_trans this hlo))
        · omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by
      by_cases hle : k <= 7
      · have hup : 8 ^ k <= 8 ^ 7 := pow_le_pow_of_le (by decide) hle
        have : ¬ (10 ^ 7 <= 8 ^ 7) := by decide
        exact False.elim (this (Nat.le_trans hk.1 hup))
      · by_cases hge : 9 <= k
        · have hlo : 8 ^ 9 <= 8 ^ k := pow_le_pow_of_le (by decide) hge
          have : 10 ^ 8 <= 8 ^ 9 := by decide
          exact False.elim (Nat.not_le_of_gt hk.2 (Nat.le_trans this hlo))
        · omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, by
      by_cases hle : k <= 8
      · have hup : 9 ^ k <= 9 ^ 8 := pow_le_pow_of_le (by decide) hle
        have : ¬ (10 ^ 8 <= 9 ^ 8) := by decide
        exact False.elim (this (Nat.le_trans hk.1 hup))
      · by_cases hge : 10 <= k
        · have hlo : 9 ^ 10 <= 9 ^ k := pow_le_pow_of_le (by decide) hge
          have : 10 ^ 9 <= 9 ^ 10 := by decide
          exact False.elim (Nat.not_le_of_gt hk.2 (Nat.le_trans this hlo))
        · omega⟩))

/-- Theorem 1b (Complete Base-10 Uniqueness for all `d >= 6`): Every admissible `d >= 6` determines a unique `k : Nat`. -/
theorem admissible10_exp_unique_of_ge_six {d k1 k2 : Nat} (hd : 6 <= d)
    (h1 : IsBandPower 10 d k1) (h2 : IsBandPower 10 d k2) : k1 = k2 := by
  by_cases h10 : 10 <= d
  · exact band_exp_unique_of_base_le (by decide : 2 <= 10) h10 h1 h2
  · have hd9 : d <= 9 := by omega
    have c1 := band10_unique_six_to_nine hd hd9 h1
    have c2 := band10_unique_six_to_nine hd hd9 h2
    omega

/-- Constructive bounded search finding the last exponent `k` with `d^k < limit` for `d >= 2`. -/
def findLastLt (d limit k fuel : Nat) : Nat :=
  match fuel with
  | 0 => k
  | fuel' + 1 =>
    if d ^ (k + 1) < limit then findLastLt d limit (k + 1) fuel' else k

theorem id_lt_pow_of_two_le {d : Nat} (hd : 2 <= d) : forall k : Nat, k < d ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => by
    have ih := id_lt_pow_of_two_le hd k
    have h2 : d ^ k * 2 <= d ^ k * d := Nat.mul_le_mul_left (d ^ k) hd
    have : k + 1 < d ^ k * 2 := by omega
    exact Nat.lt_of_lt_of_le this h2

theorem findLastLt_spec {d limit : Nat} (hd : 2 <= d) :
    forall (k fuel : Nat), d ^ k < limit -> k + fuel >= limit ->
      d ^ (findLastLt d limit k fuel) < limit /\ limit <= d ^ (findLastLt d limit k fuel + 1)
  | k, 0, hlt, hsum => by
    simp [findLastLt]
    refine ⟨hlt, ?_⟩
    have : k + 1 < d ^ (k + 1) := id_lt_pow_of_two_le hd (k + 1)
    omega
  | k, fuel' + 1, hlt, hsum => by
    unfold findLastLt
    split
    · next hnext =>
      exact findLastLt_spec hd (k + 1) fuel' hnext (by omega)
    · next hnot =>
      exact ⟨hlt, Nat.le_of_not_lt hnot⟩

/-- Theorem 2 (Constructive Zero-Choice Multi-Base Small-Digit Admissibility): For all `b >= 2` and `1 <= d <= b`, `IsAdmissibleBase b d`. -/
theorem admissibleBase_of_le_base {b d : Nat} (hb : 2 <= b) (hd1 : 1 <= d) (hdb : d <= b) :
    IsAdmissibleBase b d := by
  refine ⟨hd1, ?_⟩
  by_cases h1 : d = 1
  · subst h1
    refine ⟨0, ?_, ?_⟩
    · simp
    · simp
      omega
  · have hd2 : 2 <= d := by omega
    have hlim : 1 < b ^ d := by
      have h0 : b ^ 0 < b ^ d := pow_lt_pow_of_lt hb (by omega : 0 < d)
      simpa using h0
    let k := findLastLt d (b ^ d) 0 (b ^ d)
    have hspec := findLastLt_spec hd2 0 (b ^ d) (by simpa using hlim) (by omega)
    refine ⟨k, ?_, hspec.1⟩
    have hmul_b : b ^ (d - 1) * b = b ^ d := pow_pred_mul_self hd1
    have hmul_d : d ^ (k + 1) <= d ^ k * b := by
      simpa [Nat.pow_succ] using Nat.mul_le_mul_left (d ^ k) hdb
    have hcomb : b ^ (d - 1) * b <= d ^ k * b := by
      rw [hmul_b]
      exact Nat.le_trans hspec.2 hmul_d
    have hbpos : 0 < b := by omega
    exact Nat.le_of_mul_le_mul_right hcomb hbpos

/-- Reciprocal-Bernoulli Telescoping Lemma: `(b - u) * (b + 1)^u <= b^(u + 1)` for all `u <= b`. -/
theorem bernoulli_reciprocal_pow (b : Nat) : forall u : Nat, u <= b -> (b - u) * (b + 1) ^ u <= b ^ (u + 1)
  | 0, _ => by simp
  | u + 1, hu => by
    have ih := bernoulli_reciprocal_pow b u (by omega : u <= b)
    have hstep : (b - (u + 1)) * (b + 1) <= b * (b - u) := by
      have hsub : b - (u + 1) = (b - u) - 1 := by omega
      rw [hsub]
      cases hbu : b - u with
      | zero => omega
      | succ t =>
        have htb : t < b := by
          have : b - u <= b := Nat.sub_le b u
          omega
        have hsub1 : t + 1 - 1 = t := by omega
        rw [hsub1, Nat.mul_add t b 1, Nat.mul_add b t 1, Nat.mul_comm t b]
        omega
    calc
      (b - (u + 1)) * (b + 1) ^ (u + 1)
        = ((b - (u + 1)) * (b + 1)) * (b + 1) ^ u := by
            rw [Nat.pow_succ, Nat.mul_comm ((b + 1) ^ u) (b + 1), <- Nat.mul_assoc]
      _ <= (b * (b - u)) * (b + 1) ^ u := Nat.mul_le_mul_right ((b + 1) ^ u) hstep
      _ = b * ((b - u) * (b + 1) ^ u) := by rw [Nat.mul_assoc]
      _ <= b * b ^ (u + 1) := Nat.mul_le_mul_left b ih
      _ = b ^ (u + 2) := by rw [Nat.pow_succ b (u + 1), Nat.mul_comm]

/-- Universal Euler-e Bound on `Nat`: `(b + 1)^b < b^(b + 1)` for all `b >= 3` (constructive, zero choice). -/
theorem succ_pow_lt_pow_succ {b : Nat} (hb : 3 <= b) : (b + 1) ^ b < b ^ (b + 1) := by
  by_cases hb3 : b = 3
  · subst hb3; decide
  · by_cases hb4 : b = 4
    · subst hb4; decide
    · have _hb5 : 5 <= b := by omega
      let u := b / 2
      let v := b - u
      have hu_le : u <= b := Nat.div_le_self b 2
      have hv_le : v <= b := Nat.sub_le b u
      have hbu : b - u = v := rfl
      have hbv : b - v = u := by omega
      have huv : u + v = b := by omega
      have h1 : v * (b + 1) ^ u <= b ^ (u + 1) := by
        simpa [hbu] using bernoulli_reciprocal_pow b u hu_le
      have h2 : u * (b + 1) ^ v <= b ^ (v + 1) := by
        simpa [hbv] using bernoulli_reciprocal_pow b v hv_le
      have hprod : (v * (b + 1) ^ u) * (u * (b + 1) ^ v) <= b ^ (u + 1) * b ^ (v + 1) := Nat.mul_le_mul h1 h2
      have hlhs : (v * (b + 1) ^ u) * (u * (b + 1) ^ v) = (u * v) * (b + 1) ^ b := by
        calc
          (v * (b + 1) ^ u) * (u * (b + 1) ^ v)
            = v * ((b + 1) ^ u * (u * (b + 1) ^ v)) := by rw [Nat.mul_assoc]
          _ = v * (u * ((b + 1) ^ u * (b + 1) ^ v)) := by
                rw [<- Nat.mul_assoc ((b + 1) ^ u) u _, Nat.mul_comm ((b + 1) ^ u) u, Nat.mul_assoc]
          _ = (u * v) * ((b + 1) ^ u * (b + 1) ^ v) := by rw [<- Nat.mul_assoc, Nat.mul_comm v u]
          _ = (u * v) * (b + 1) ^ b := by rw [<- Nat.pow_add, huv]
      have hrhs : b ^ (u + 1) * b ^ (v + 1) = b ^ 2 * b ^ b := by
        rw [<- Nat.pow_add]
        have hexp : (u + 1) + (v + 1) = 2 + b := by omega
        rw [hexp, Nat.pow_add]
      rw [hlhs, hrhs] at hprod
      have hb_lt_uv : b < u * v := by
        by_cases hu_eq2 : u = 2
        · have hb_eq5 : b = 5 := by omega
          subst hb_eq5
          decide
        · have hu3 : 3 <= u := by omega
          have _hv3 : 3 <= v := by omega
          have _h3v : 3 * v <= u * v := Nat.mul_le_mul_right v hu3
          omega
      have hb2_lt : b ^ 2 < (u * v) * b := by
        have hb2 : b ^ 2 = b * b := by simp [Nat.pow_succ]
        rw [hb2, Nat.mul_comm (u * v) b]
        exact Nat.mul_lt_mul_of_pos_left hb_lt_uv (by omega : 0 < b)
      have hb_pos : 0 < b ^ b := Nat.pow_pos (by omega : 0 < b)
      have hstrict : b ^ 2 * b ^ b < ((u * v) * b) * b ^ b := Nat.mul_lt_mul_of_pos_right hb2_lt hb_pos
      have hcomb : (u * v) * (b + 1) ^ b < (u * v) * b ^ (b + 1) := by
        have hrew : ((u * v) * b) * b ^ b = (u * v) * b ^ (b + 1) := by
          rw [Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm b (b ^ b)]
        rw [<- hrew]
        exact Nat.lt_of_le_of_lt hprod hstrict
      exact Nat.lt_of_mul_lt_mul_left hcomb

/-- Theorem 3a (Universal Euler Dichotomy — `d = b + 1` is ALWAYS admissible for `b >= 3`, so `d_min(b) >= b + 2`). -/
theorem admissibleBase_succ_of_three_le {b : Nat} (hb : 3 <= b) : IsAdmissibleBase b (b + 1) := by
  refine ⟨by omega, b, ?_, ?_⟩
  · simpa using pow_le_pow_left (by omega : b <= b + 1) b
  · exact succ_pow_lt_pow_succ hb

/-- Theorem 3b (Exact First Forbidden Thresholds: `d_min(2) = 3` and `17 notin D_admissible(10)` universally over all `k : Nat`). -/
theorem not_admissible_base2_three : ¬ IsAdmissibleBase 2 3 := by
  intro ⟨_, k, hk1, hk2⟩
  by_cases hle : k <= 1
  · have hup : 3 ^ k <= 3 ^ 1 := pow_le_pow_of_le (by decide) hle
    have : ¬ (2 ^ 2 <= 3 ^ 1) := by decide
    exact this (Nat.le_trans hk1 hup)
  · have hge : 2 <= k := by omega
    have hlo : 3 ^ 2 <= 3 ^ k := pow_le_pow_of_le (by decide) hge
    have : 2 ^ 3 <= 3 ^ 2 := by decide
    exact Nat.not_le_of_gt hk2 (Nat.le_trans this hlo)

theorem not_admissible10_seventeen : ¬ IsAdmissible10 17 := by
  intro ⟨_, k, hk1, hk2⟩
  by_cases hle : k <= 13
  · have hup : 17 ^ k <= 17 ^ 13 := pow_le_pow_of_le (by decide) hle
    have : ¬ (10 ^ 16 <= 17 ^ 13) := by decide
    exact this (Nat.le_trans hk1 hup)
  · have hge : 14 <= k := by omega
    have hlo : 17 ^ 14 <= 17 ^ k := pow_le_pow_of_le (by decide) hge
    have : 10 ^ 17 <= 17 ^ 14 := by decide
    exact Nat.not_le_of_gt hk2 (Nat.le_trans this hlo)

/-- Theorem 4 (Universal Power-of-Base Characterization — Bridge to OEIS A014950 for `b = 10`): For all `b >= 2, m >= 1`, `IsAdmissibleBase b (b^m) <-> m | (b^m - 1)`. -/
theorem pow_base_admissible_iff_dvd {b m : Nat} (hb : 2 <= b) (hm : 1 <= m) :
    IsAdmissibleBase b (b ^ m) ↔ m ∣ (b ^ m - 1) := by
  have hbm_pos : 1 <= b ^ m := by
    have : b ^ 0 < b ^ m := pow_lt_pow_of_lt hb (by omega : 0 < m)
    omega
  constructor
  · intro ⟨_, k, hk1, hk2⟩
    rw [<- Nat.pow_mul] at hk1 hk2
    have hge : b ^ m - 1 <= m * k := by
      by_cases hlt : m * k < b ^ m - 1
      · exact False.elim (Nat.not_le_of_gt (pow_lt_pow_of_lt hb hlt) hk1)
      · omega
    have hlt : m * k < b ^ m := by
      by_cases hle : b ^ m <= m * k
      · exact False.elim (Nat.not_le_of_gt hk2 (pow_le_pow_of_le (by omega : 1 <= b) hle))
      · omega
    have heq : b ^ m - 1 = m * k := by omega
    exact ⟨k, heq⟩
  · intro ⟨k, hk⟩
    refine ⟨hbm_pos, k, ?_, ?_⟩
    · rw [<- Nat.pow_mul, <- hk]
      exact Nat.le_refl _
    · rw [<- Nat.pow_mul, <- hk]
      exact pow_lt_pow_of_lt hb (by omega : b ^ m - 1 < b ^ m)

/-- Helper: `10^n % 3 = 1` for all `n : Nat`. -/
theorem ten_pow_mod_three : forall n : Nat, 10 ^ n % 3 = 1
  | 0 => rfl
  | n + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, ten_pow_mod_three n]

/-- Algebraic cube-minus-one factorization on `Nat`: `(a - 1) * (a * a + a + 1) = a ^ 3 - 1` for `1 <= a`. -/
theorem cube_sub_one_factor {a : Nat} (ha : 1 <= a) :
    (a - 1) * (a * a + a + 1) = a ^ 3 - 1 := by
  cases a with
  | zero => omega
  | succ n =>
    have hpow3 : (n + 1) ^ 3 = (n + 1) * (n + 1) * (n + 1) := by
      simp [Nat.pow_succ]
    rw [hpow3]
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub]
    have expand1 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    rw [expand1]
    have h1 : (n * n + 2 * n + 1) * (n + 1) = n * (n * n + 2 * n + 1 + (n + 1) + 1) + 1 := by
      calc
        (n * n + 2 * n + 1) * (n + 1)
          = (n * n + 2 * n + 1) * n + (n * n + 2 * n + 1) * 1 := by rw [Nat.mul_add]
        _ = n * (n * n + 2 * n + 1) + (n * n + n + n + 1) := by rw [Nat.mul_comm _ n]; omega
        _ = n * (n * n + 2 * n + 1) + (n * (n + 2) + 1) := by
            have _hnn : n * (n + 2) = n * n + n + n := by rw [Nat.mul_add]; omega
            omega
        _ = n * (n * n + 2 * n + 1 + (n + 2)) + 1 := by
            rw [Nat.mul_add n (n * n + 2 * n + 1) (n + 2)]
            omega
        _ = n * (n * n + 2 * n + 1 + (n + 1) + 1) + 1 := by
            have h2 : n * n + 2 * n + 1 + (n + 2) = n * n + 2 * n + 1 + (n + 1) + 1 := by omega
            rw [h2]
    rw [h1]
    omega

/-- Theorem 5 (Lifting-the-Exponent Inductive Tower): `3^r | (10^(3^r) - 1)` and `IsAdmissible10 (10^(3^r))` for ALL `r : Nat` (proving `D_admissible` and `S_selfpow` are infinite). -/
theorem three_pow_dvd_ten_pow_three_pow_sub_one : forall r : Nat, (3 ^ r) ∣ (10 ^ (3 ^ r) - 1)
  | 0 => ⟨9, by decide⟩
  | r + 1 => by
    rcases three_pow_dvd_ten_pow_three_pow_sub_one r with ⟨t, ht⟩
    let a := 10 ^ (3 ^ r)
    have ha1 : 1 <= a := by
      have : 10 ^ 0 <= 10 ^ (3 ^ r) := pow_le_pow_of_le (by decide) (Nat.zero_le _)
      simpa using this
    have hmod : a % 3 = 1 := ten_pow_mod_three (3 ^ r)
    have _hsq_mod : (a * a) % 3 = 1 := by
      rw [Nat.mul_mod, hmod]
    have hquad_mod : (a * a + a + 1) % 3 = 0 := by omega
    have hquad_dvd : 3 ∣ (a * a + a + 1) := Nat.dvd_of_mod_eq_zero hquad_mod
    rcases hquad_dvd with ⟨u, hu⟩
    have hpow3 : 10 ^ (3 ^ (r + 1)) = a ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_mul]
    rw [hpow3, <- cube_sub_one_factor ha1, ht, hu]
    refine ⟨t * u, ?_⟩
    rw [Nat.pow_succ]
    calc
      (3 ^ r * t) * (3 * u) = 3 ^ r * (t * (3 * u)) := by rw [Nat.mul_assoc]
      _ = 3 ^ r * (3 * (t * u)) := by rw [<- Nat.mul_assoc t 3 u, Nat.mul_comm t 3, Nat.mul_assoc 3 t u]
      _ = (3 ^ r * 3) * (t * u) := by rw [<- Nat.mul_assoc]

theorem infinite_admissible10_tower (r : Nat) : IsAdmissible10 (10 ^ (3 ^ r)) := by
  have hpos : 1 <= 3 ^ r := pow_le_pow_of_le (by decide : 1 <= 3) (Nat.zero_le r)
  exact (pow_base_admissible_iff_dvd (by decide : 2 <= 10) hpos).mpr
    (three_pow_dvd_ten_pow_three_pow_sub_one r)

/-- Theorem 6 (Infinite Non-Admissible Complement Family): If `2 | m` or `5 | m` (`m >= 1`), `10^m` is NOT admissible in base 10. -/
theorem not_admissible10_pow10_of_two_or_five_dvd {m : Nat} (hm : 1 <= m)
    (h25 : 2 ∣ m \/ 5 ∣ m) : ¬ IsAdmissible10 (10 ^ m) := by
  intro hadm
  have hdvd : m ∣ (10 ^ m - 1) := (pow_base_admissible_iff_dvd (by decide : 2 <= 10) hm).mp hadm
  have h10m : 10 ^ m = 10 ^ (m - 1) * 10 := (pow_pred_mul_self hm).symm
  have _hpos : 1 <= 10 ^ (m - 1) := pow_le_pow_of_le (by decide) (Nat.zero_le _)
  rcases h25 with h2 | h5
  · have h2sub : 2 ∣ (10 ^ m - 1) := Nat.dvd_trans h2 hdvd
    have hmod : (10 ^ m - 1) % 2 = 1 := by
      rw [h10m]
      omega
    have : (10 ^ m - 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2sub
    omega
  · have h5sub : 5 ∣ (10 ^ m - 1) := Nat.dvd_trans h5 hdvd
    have hmod : (10 ^ m - 1) % 5 = 4 := by
      rw [h10m]
      omega
    have : (10 ^ m - 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5sub
    omega

/-- Base-10 digit sum and universal OEIS A113010 obstruction on power-of-10 digit bands `d = 10^m` (`m >= 1`). -/
def digitSum10 (n : Nat) : Nat :=
  if n < 10 then n else (n % 10) + digitSum10 (n / 10)

theorem digitSum10_ten_mul {x : Nat} (hx : 1 <= x) : digitSum10 (x * 10) = digitSum10 x := by
  rw [digitSum10]
  have hnot : ¬ (x * 10 < 10) := by omega
  have hmod : (x * 10) % 10 = 0 := Nat.mul_mod_left x 10
  have hdiv : (x * 10) / 10 = x := by omega
  simp [hnot, hmod, hdiv]

theorem digitSum10_pow10 : forall k : Nat, digitSum10 (10 ^ k) = 1
  | 0 => by
    change digitSum10 1 = 1
    rw [digitSum10]
    simp
  | k + 1 => by
    rw [Nat.pow_succ]
    have hpos : 1 <= 10 ^ k := pow_le_pow_of_le (by decide) (Nat.zero_le k)
    rw [digitSum10_ten_mul hpos, digitSum10_pow10 k]

/-- Theorem 7 (Universal OEIS A113010 Power-of-10 Band Obstruction): For all `m >= 1` and `k : Nat`,
    if `(10^m)^k` has `10^m` digits, then `k != digitSum10 ((10^m)^k)`. -/
theorem pow10_band_no_a113010_fixed_point {m k : Nat} (hm : 1 <= m)
    (hband : IsBandPower 10 (10 ^ m) k) : k ≠ digitSum10 ((10 ^ m) ^ k) := by
  rcases hband with ⟨hk1, hk2⟩
  rw [<- Nat.pow_mul] at hk1 hk2 ⊢
  have hge : 10 ^ m - 1 <= m * k := by
    by_cases hlt : m * k < 10 ^ m - 1
    · exact False.elim (Nat.not_le_of_gt (pow_lt_pow_of_lt (by decide) hlt) hk1)
    · omega
  have hlt : m * k < 10 ^ m := by
    by_cases hle : 10 ^ m <= m * k
    · exact False.elim (Nat.not_le_of_gt hk2 (pow_le_pow_of_le (by decide) hle))
    · omega
  have _hpos_m : 1 <= 10 ^ m := pow_le_pow_of_le (by decide) (Nat.zero_le m)
  have heq : m * k = 10 ^ m - 1 := by omega
  rw [heq, digitSum10_pow10]
  intro hk_one
  rw [hk_one, Nat.mul_one] at heq
  have hgt : m + 1 < 10 ^ m := by
    have _h2 : m < 2 ^ m := id_lt_pow_of_two_le (by decide : 2 <= 2) m
    have h2_10 : forall x : Nat, 1 <= x -> 2 ^ x + 1 < 10 ^ x := by
      intro x hx
      induction x with
      | zero => omega
      | succ y ih =>
        by_cases hy : y = 0
        · subst hy; decide
        · have hy1 : 1 <= y := by omega
          have _ihy := ih hy1
          rw [Nat.pow_succ, Nat.pow_succ]
          omega
    have _ := h2_10 m hm
    omega
  omega

end Oeis20700Structure

#print axioms Oeis20700Structure.admissible10_exp_unique_of_ge_six
#print axioms Oeis20700Structure.admissibleBase_of_le_base
#print axioms Oeis20700Structure.admissibleBase_succ_of_three_le
#print axioms Oeis20700Structure.not_admissible_base2_three
#print axioms Oeis20700Structure.not_admissible10_seventeen
#print axioms Oeis20700Structure.pow_base_admissible_iff_dvd
#print axioms Oeis20700Structure.infinite_admissible10_tower
#print axioms Oeis20700Structure.not_admissible10_pow10_of_two_or_five_dvd
#print axioms Oeis20700Structure.pow10_band_no_a113010_fixed_point
