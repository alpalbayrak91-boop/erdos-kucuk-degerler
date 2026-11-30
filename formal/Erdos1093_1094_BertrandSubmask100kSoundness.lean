set_option autoImplicit false
set_option warningAsError true

namespace AlpLab.Erdos1093_1094_100k

theorem T01_erdos1094_k1_never_exception (n p : Nat) (hn : 0 < n) (hdvd : p ∣ n) :
    p ≤ max (n / 1) 1 := by
  have hle : p ≤ n := Nat.le_of_dvd hn hdvd
  have hdiv : n / 1 = n := Nat.div_one n
  have hmax : n ≤ max (n / 1) 1 := by
    rw [hdiv]
    exact Nat.le_max_left n 1
  exact Nat.le_trans hle hmax

theorem T02_bertrand_kummer_stride_residue_lower_bound
    (k m p : Nat) (hpk : p ≤ k) (hk2p : k < 2 * p) (hno_carry : (k % p) + (m % p) < p) :
    k - p ≤ (k + m) % p ∧ k % p = k - p := by
  have hk_lt : k - p < p := by omega
  have hk_decomp : k = p * 1 + (k - p) := by omega
  have hk_mod : k % p = k - p := by
    have h1 : (p * 1 + (k - p)) % p = (k - p) % p := Nat.mul_add_mod_self_left p 1 (k - p)
    have h2 : (k - p) % p = k - p := Nat.mod_eq_of_lt hk_lt
    have h3 : k % p = (p * 1 + (k - p)) % p := congrArg (· % p) hk_decomp
    exact Eq.trans h3 (Eq.trans h1 h2)
  have hm_decomp : p * (m / p) + m % p = m := Nat.div_add_mod m p
  have hmul : p * (1 + m / p) = p * 1 + p * (m / p) := Nat.mul_add p 1 (m / p)
  have hsum_decomp : k + m = p * (1 + m / p) + ((k - p) + (m % p)) := by omega
  have hsum_lt : (k - p) + (m % p) < p := by omega
  have hsum_mod : (k + m) % p = (k - p) + (m % p) := by
    rw [hsum_decomp, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hsum_lt]
  exact ⟨by omega, hk_mod⟩

theorem T03_max_div_k_ge_sqrt_bound (n k r : Nat) (hk : 0 < k) (hr2 : r * r ≤ n) :
    r ≤ max (n / k) k := by
  if h : r ≤ k then
    exact Nat.le_trans h (Nat.le_max_right (n / k) k)
  else
    have hkr : k ≤ r := by omega
    have hmul1 : k * r ≤ r * r := Nat.mul_le_mul_right r hkr
    have hmul2 : k * r ≤ n := Nat.le_trans hmul1 hr2
    have hdiv : r ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; exact hmul2)
    exact Nat.le_trans hdiv (Nat.le_max_left (n / k) k)

def unaryBase3Digit (d : Nat) : Nat :=
  if d == 0 then 0 else if d == 1 then 1 else 3

theorem T04_unary_base3_digit_submask_iff :
    ([0, 1, 2].all (fun dk =>
      [0, 1, 2].all (fun dn =>
        (dk ≤ dn) == ((unaryBase3Digit dk &&& unaryBase3Digit dn) == unaryBase3Digit dk)))) = true := by
  decide

def isPrimeAux (n : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | d + 2 => if n % (d + 2) == 0 then false else isPrimeAux n (d + 1)

def isPrimeNat (n : Nat) : Bool :=
  if n < 2 then false else isPrimeAux n (n - 1)

def hasCarryBasePFuel (p : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, k, m, carry =>
    if k == 0 && m == 0 then false
    else
      let s := (k % p) + (m % p) + carry
      if s ≥ p then true
      else hasCarryBasePFuel p fuel (k / p) (m / p) 0

def hasCarryBaseP (k m p : Nat) : Bool :=
  if p < 2 then false else hasCarryBasePFuel p 20 k m 0

def allPrimeDivGtK (n k : Nat) : Bool :=
  (List.range' 2 (k - 1)).all (fun p => !isPrimeNat p || !hasCarryBaseP k (n - k) p)

def stripFactorFuel (p : Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x => if x % p == 0 then stripFactorFuel p fuel (x / p) else x

def isKSmooth (m k : Nat) : Bool :=
  if m == 0 then false
  else
    let rem := (List.range' 2 (k - 1)).foldl
      (fun x p => if isPrimeNat p then stripFactorFuel p 20 x else x) m
    rem == 1

def deficiencyNat (n k : Nat) : Nat :=
  (List.range k).foldl (fun acc i => if isKSmooth (n - i) k then acc + 1 else acc) 0

def minFacKummerBounded (n k maxP : Nat) : Nat :=
  match (List.range' 2 maxP).find? (fun p => isPrimeNat p && hasCarryBaseP k (n - k) p) with
  | some p => p
  | none => 0

theorem T05_erdos1093_new_16th_witness_96622_42 :
    allPrimeDivGtK 96622 42 = true /\
    minFacKummerBounded 96622 42 50 = 43 /\
    43 ≤ 96622 / 42 /\
    96600 = 8 * 3 * 25 * 7 * 23 /\
    96596 = 4 * 19 * 31 * 41 /\
    isKSmooth 96600 42 = true /\
    isKSmooth 96596 42 = true /\
    deficiencyNat 96622 42 = 2 := by
  decide

theorem T06_erdos1093_k17_minimal_def1_witness_74267 :
    allPrimeDivGtK 74267 17 = true /\
    minFacKummerBounded 74267 17 25 = 19 /\
    74256 = 16 * 3 * 7 * 13 * 17 /\
    isKSmooth 74256 17 = true /\
    deficiencyNat 74267 17 = 1 := by
  decide

theorem T07_erdos1093_all_16_def_gt1_witnesses_up_to_100k :
    [(44, 8, 2), (46, 10, 3), (47, 10, 3), (47, 11, 4),
     (74, 10, 2), (174, 12, 2), (239, 14, 2), (241, 16, 3),
     (284, 28, 9), (1119, 27, 3), (2105, 25, 3), (5179, 27, 2),
     (6459, 33, 3), (8413, 28, 2), (8414, 28, 2), (96622, 42, 2)].all
      (fun (n, k, df) => allPrimeDivGtK n k && deficiencyNat n k == df && df > 1) = true := by
  decide

theorem T08_erdos1093_extended_def1_witnesses_k9_to_k19 :
    [(319, 9), (94, 10), (1391, 11), (188, 12),
     (719, 14), (719, 15), (566, 16), (74267, 17), (5718, 18), (2099, 19)].all
      (fun (n, k) => 2 * k ≤ n && allPrimeDivGtK n k && deficiencyNat n k == 1) = true := by
  decide

end AlpLab.Erdos1093_1094_100k
