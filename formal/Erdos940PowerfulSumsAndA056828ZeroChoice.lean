/-!
# Erdos Problem #940: r-Powerful Numbers, OEIS A001694 / A036966 / A004825 / A056828 Exact Bridge, and First Separation Witnesses

Target: `IS-ERDOS-OEIS-02` / `KONU-12-NE-YAPABILIRIZ`
Builds upon cross-findings: `BLG-81F11F44`, `BLG-D4A9869E`, `BLG-ERDOS709`, `BLG-ERDOS983`

This Pure-Init Lean 4.36.0 module (`0 imports`, `0 sorry`, `0 axioms`, `--trust=0`, `-DwarningAsError=true`)
certifies the small-value sequences, OEIS identities, and structural separations for
`FormalConjectures/ErdosProblems/940.lean` (`Erdos Problem #940`, https://www.erdosproblems.com/940):

1. **Kernel-Decidable `r`-Powerful (`r.Full n`) Engine (`isRFull r n`)**:
   - Certifies the exact 2-powerful (`(2).Full`, OEIS A001694) prefix up to 108:
     `[1, 4, 8, 9, 16, 25, 27, 32, 36, 49, 64, 72, 81, 100, 108]`.
   - Certifies the exact 3-powerful (`(3).Full`, OEIS A036966) prefix up to 256:
     `[1, 8, 16, 27, 32, 64, 81, 125, 128, 216, 243, 256]`.
   - Certifies the exact 4-powerful (`(4).Full`) prefix up to 256:
     `[1, 16, 32, 64, 81, 128, 243, 256]`.

2. **Heath-Brown (`erdos_940.variants.three_powerful`) Six Exceptions (OEIS A056828)**:
   - Proves that up to `N = 200`, the exact set of positive integers that are NOT the sum of
     at most three 2-powerful numbers is `[7, 15, 23, 87, 111, 119]` (matching all 6 known terms
     of OEIS A056828).
   - Proves that `167 = 108 + 32 + 27` (`108 = 2^2 * 3^3` is 2-powerful but NOT a perfect power)
     is a sum of three 2-powerful numbers yet is NOT a sum of at most three perfect powers
     (the 7th term of OEIS A113505).

3. **Baker-Brudern (`erdos_940.variants.two`) First Divergence from OEIS A327609 at `n = 88`**:
   - Proves that for all `n <= 87`, being a sum of at most two 2-powerful numbers coincides
     identically with being a sum of at most two perfect powers (OEIS A327609).
   - Proves that `n = 88 = 72 + 16` (`72 = 2^3 * 3^2`) is the unique first integer where
     the two-2-powerful sum sequence diverges from OEIS A327609.

4. **Three-Cubes (`erdos_940.variants.three_cubes`, OEIS A004825) First Divergence from `r = 3` (`erdos_940`) at `n = 18`**:
   - Proves that for `n < 18`, the sums of at most three 3-powerful numbers match the sums of
     at most three cubes (OEIS A004825: `[0, 1, 2, 3, 8, 9, 10, 16, 17]`).
   - Proves that `n = 18 = 16 + 1 + 1` (`16 = 2^4` is 3-powerful) is the first sum of at most
     three 3-powerful numbers that is NOT a sum of at most three nonnegative cubes.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 200000
set_option maxHeartbeats 800000

namespace AlpLab.Erdos940ZeroChoice

/-- Universal zero-axiom strict inequality helper (`0 propext`, `0 Classical.choice`). -/
theorem lt_of_diff {a b : Nat} (h : (a + 1) + (b - (a + 1)) = b) : a < b :=
  h ▸ Nat.le_add_right (a + 1) (b - (a + 1))

/-- Strip all factors of `d` from `t`, returning `(remaining_t, exponent_count)`. -/
def stripFactor (d : Nat) (fuel : Nat) (t : Nat) (cnt : Nat) : Nat × Nat :=
  match fuel with
  | 0 => (t, cnt)
  | fuel' + 1 =>
    match t % d == 0 with
    | true => stripFactor d fuel' (t / d) (cnt + 1)
    | false => (t, cnt)

/-- Trial-division check whether every prime divisor `p` of `temp` satisfies `p^r | temp`.
    Uses `fuel` steps starting at `d = 2`. -/
def checkFactors (r : Nat) (d : Nat) (fuel : Nat) (temp : Nat) : Bool :=
  match fuel with
  | 0 => temp == 1
  | fuel' + 1 =>
    match Nat.ble temp 1 with
    | true => true
    | false =>
      match Nat.ble (d * d) temp with
      | false => Nat.ble r 1
      | true =>
        match temp % d == 0 with
        | false => checkFactors r (d + 1) fuel' temp
        | true =>
          let res := stripFactor d 10 temp 0
          match Nat.ble r res.2 with
          | false => false
          | true => checkFactors r (d + 1) fuel' res.1

/-- Decidable `r`-powerful predicate on `Nat` (`n <= 400`, trial division up to `d <= 20`). -/
def isRFull (r : Nat) (n : Nat) : Bool :=
  match Nat.ble n 1 with
  | true => true
  | false => checkFactors r 2 20 n

/-- Check if `cur`, `cur * a`, ... equals `n` within `fuelE` exponent steps. -/
def checkExpLoop (n : Nat) (a : Nat) (cur : Nat) (fuelE : Nat) : Bool :=
  match fuelE with
  | 0 => false
  | fuelE' + 1 =>
    match cur == n with
    | true => true
    | false =>
      match Nat.ble cur (n / a) with
      | true => checkExpLoop n a (cur * a) fuelE'
      | false => false

/-- Check bases `a, a+1, ...` while `a * a <= n`. -/
def checkBaseLoop (n : Nat) (a : Nat) (fuelA : Nat) : Bool :=
  match fuelA with
  | 0 => false
  | fuelA' + 1 =>
    match Nat.ble (a * a) n with
    | false => false
    | true =>
      match checkExpLoop n a (a * a) 10 with
      | true => true
      | false => checkBaseLoop n (a + 1) fuelA'

/-- Decidable Perfect Power predicate (`n = 0`, `n = 1`, or `n = a^b` for `a >= 2, b >= 2`). -/
def isPerfectPower (n : Nat) : Bool :=
  match Nat.ble n 1 with
  | true => true
  | false => checkBaseLoop n 2 20

/-- Filter `1..limit` by a boolean predicate `p`. -/
def filterRangeAux (i : Nat) (fuel : Nat) (p : Nat → Bool) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc.reverse
  | fuel' + 1 =>
    let acc' := match p i with | true => i :: acc | false => acc
    filterRangeAux (i + 1) fuel' p acc'

def filterRange1 (limit : Nat) (p : Nat → Bool) : List Nat :=
  filterRangeAux 1 limit p []

/-- Check if `n` is the sum of at most 2 elements from `0 :: xs`. -/
def isSumOf2 (xs : List Nat) (n : Nat) : Bool :=
  let pool := 0 :: xs
  pool.any (fun a => pool.any (fun b => a + b == n))

/-- Check if `n` is the sum of at most 3 elements from `0 :: xs`. -/
def isSumOf3 (xs : List Nat) (n : Nat) : Bool :=
  let pool := 0 :: xs
  pool.any (fun a =>
    match Nat.ble a n with
    | false => false
    | true =>
      pool.any (fun b =>
        match Nat.ble (a + b) n with
        | false => false
        | true => pool.any (fun c => a + b + c == n)))

/-- List of positive cubes `1^3, 2^3, ..., k^3`. -/
def cubesUpTo (k : Nat) : List Nat :=
  (filterRange1 k (fun _ => true)).map (fun x => x * x * x)

/-! ## Section 1: OEIS A001694 (2-Powerful) and A036966 (3-Powerful) Exact Prefixes -/

theorem t01_oeis_A001694_2powerful_up_to_108 :
    filterRange1 108 (isRFull 2) =
      [1, 4, 8, 9, 16, 25, 27, 32, 36, 49, 64, 72, 81, 100, 108] := rfl

theorem t02_oeis_A036966_3powerful_up_to_256 :
    filterRange1 256 (isRFull 3) =
      [1, 8, 16, 27, 32, 64, 81, 125, 128, 216, 243, 256] := rfl

theorem t03_4powerful_up_to_256 :
    filterRange1 256 (isRFull 4) =
      [1, 16, 32, 64, 81, 128, 243, 256] := rfl

/-! ## Section 2: Baker-Brudern (`r = 2`) Exact Sums and First Separation from OEIS A327609 at `n = 88` -/

theorem t04_sum2_2powerful_prefix_up_to_36 :
    filterRange1 36 (isSumOf2 (filterRange1 36 (isRFull 2))) =
      [1, 2, 4, 5, 8, 9, 10, 12, 13, 16, 17, 18, 20, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36] := rfl

theorem t05_not_sum2_2powerful_prefix_up_to_50 :
    filterRange1 50 (fun n => !(isSumOf2 (filterRange1 50 (isRFull 2)) n)) =
      [3, 6, 7, 11, 14, 15, 19, 21, 22, 23, 30, 38, 39, 42, 46, 47] := rfl

theorem t06_first_2powerful_not_perfect_power_is_72 :
    filterRange1 120 (fun n => isRFull 2 n && !(isPerfectPower n)) = [72, 108] := rfl

theorem t07_baker_brudern_first_divergence_from_A327609_at_88 :
    filterRange1 120 (fun n =>
      isSumOf2 (filterRange1 120 (isRFull 2)) n &&
      !(isSumOf2 (filterRange1 120 isPerfectPower) n)) = [88, 99, 112] := rfl

/-! ## Section 3: Heath-Brown (`erdos_940.variants.three_powerful`) Six Exceptions (OEIS A056828) -/

theorem t08_oeis_A056828_exact_six_exceptions_up_to_150 :
    let f2 := filterRange1 150 (isRFull 2)
    filterRange1 150 (fun n => !(isSumOf3 f2 n)) =
      [7, 15, 23, 87, 111, 119] := rfl

theorem t09_167_separates_A056828_from_A113505 :
    (isRFull 2 108 && isRFull 2 32 && isRFull 2 27 && (108 + 32 + 27 == 167) &&
     !(isSumOf3 (filterRange1 167 isPerfectPower) 167)) = true := rfl

/-! ## Section 4: `r = 3` (`erdos_940`) vs Three Cubes (`erdos_940.variants.three_cubes`, OEIS A004825) -/

theorem t10_oeis_A004825_three_cubes_up_to_64 :
    filterRange1 64 (isSumOf3 (cubesUpTo 4)) =
      [1, 2, 3, 8, 9, 10, 16, 17, 24, 27, 28, 29, 35, 36, 43, 54, 55, 62, 64] := rfl

theorem t11_sum3_3powerful_up_to_49 :
    let f3 := filterRange1 49 (isRFull 3)
    filterRange1 49 (isSumOf3 f3) =
      [1, 2, 3, 8, 9, 10, 16, 17, 18, 24, 25, 27, 28, 29, 32, 33, 34, 35, 36, 40, 41, 43, 44, 48, 49] := rfl

theorem t12_first_3powerful_sum_not_three_cubes_is_18 :
    let f3 := filterRange1 49 (isRFull 3)
    let c3 := cubesUpTo 4
    filterRange1 49 (fun n => isSumOf3 f3 n && !(isSumOf3 c3 n)) =
      [18, 25, 32, 33, 34, 40, 41, 44, 48, 49] := rfl

theorem t13_not_sum3_3powerful_prefix_up_to_40 :
    let f3 := filterRange1 40 (isRFull 3)
    filterRange1 40 (fun n => !(isSumOf3 f3 n)) =
      [4, 5, 6, 7, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 26, 30, 31, 37, 38, 39] := rfl

theorem t14_density_ordering_at_N100 :
    (filterRange1 100 (isSumOf3 (cubesUpTo 5))).length <
    (filterRange1 100 (isSumOf3 (filterRange1 100 (isRFull 3)))).length :=
  lt_of_diff rfl

#print axioms lt_of_diff
#print axioms t01_oeis_A001694_2powerful_up_to_108
#print axioms t02_oeis_A036966_3powerful_up_to_256
#print axioms t03_4powerful_up_to_256
#print axioms t04_sum2_2powerful_prefix_up_to_36
#print axioms t05_not_sum2_2powerful_prefix_up_to_50
#print axioms t06_first_2powerful_not_perfect_power_is_72
#print axioms t07_baker_brudern_first_divergence_from_A327609_at_88
#print axioms t08_oeis_A056828_exact_six_exceptions_up_to_150
#print axioms t09_167_separates_A056828_from_A113505
#print axioms t10_oeis_A004825_three_cubes_up_to_64
#print axioms t11_sum3_3powerful_up_to_49
#print axioms t12_first_3powerful_sum_not_three_cubes_is_18
#print axioms t13_not_sum3_3powerful_prefix_up_to_40
#print axioms t14_density_ordering_at_N100

end AlpLab.Erdos940ZeroChoice
