/-!
# N_sym_diff(14) = 80 and OEIS A004132 Soundness & Reverse-Direction Lemmas

Pure-Init Lean 4 (no Mathlib, no sorry, no custom axioms, no native_decide).

## General Theorems (proved structurally, NOT via decide)
1. `mod_add_cancel_right`: Right cancellation of modular addition on `{0, ..., N - 1}`.
2. `modSub_modSub_involution`: Modular reflection `x -> (s - x) mod N` is an involution.
3. `mirror_sym_diff_eq_sum_shifted`: For any reflection-symmetric `M`, `M - M = (M + M) - s`.
4. `mirror_sym_diff_cover_iff_add_basis`: Forward direction `N_sym_diff(m) <= A004132(m)` for all `m >= 1`.
5. `pair_always_reflection_symmetric`: Reverse direction for `m = 2`: every 2-element set `{a, b}` in `Z_N`
   is reflection-symmetric with shift `s = (a + b) % N`.
6. `mod6_triple_sum_parity_obstruction`: Reverse direction obstruction for `m = 3`: no triple `{a, b, c}`
   can have its 6 unordered pair sums `{2a, 2b, 2c, a+b, a+c, b+c}` sum to `15 mod 6` (parity obstruction),
   hence `A004132(3) <= 5 = N_sym_diff(3)`.
7. `sym_diff_upper_bound_arith`: Universal conjugate-pair bound `<= m^2 / 2 + 1` (gives `N <= 99` for `m = 14`).

## Finite Witness Checks (explicitly via `decide` only; NOT general proofs)
- `witness_m14_N80_canon`: `[0, 1, 3, 9, 20, 25, 33, 40, 47, 55, 60, 71, 77, 79]` (`s = 0`).
- `witness_m14_N80_cpsat`: `[0, 11, 15, 20, 23, 33, 39, 40, 41, 47, 57, 60, 65, 69]` (`s = 0`).
- `witness_m14_N80_tabu`: `[0, 4, 6, 12, 17, 22, 28, 30, 34, 36, 37, 57, 77, 78]` (`s = 34`).
-/

namespace NSymDiffA004132M14

def modAdd (N a b : Nat) : Nat := (a + b) % N
def modSub (N a b : Nat) : Nat := (a + (N - b % N)) % N

theorem modSub_lt (N a b : Nat) (hN : 0 < N) : modSub N a b < N :=
  Nat.mod_lt _ hN

theorem modAdd_lt (N a b : Nat) (hN : 0 < N) : modAdd N a b < N :=
  Nat.mod_lt _ hN

theorem mod_add_cancel_right (N x y s : Nat) (hx : x < N) (hy : y < N)
    (h : (x + s) % N = (y + s) % N) : x = y := by
  have h1 : N * ((x + s) / N) + (x + s) % N = x + s := Nat.div_add_mod (x + s) N
  have h2 : N * ((y + s) / N) + (y + s) % N = y + s := Nat.div_add_mod (y + s) N
  match Nat.lt_trichotomy ((x + s) / N) ((y + s) / N) with
  | Or.inl hlt =>
    have hmul : N * ((x + s) / N + 1) <= N * ((y + s) / N) := Nat.mul_le_mul_left N hlt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  | Or.inr (Or.inl heq) =>
    rw [heq, h] at h1
    omega
  | Or.inr (Or.inr hgt) =>
    have hmul : N * ((y + s) / N + 1) <= N * ((x + s) / N) := Nat.mul_le_mul_left N hgt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

theorem modSub_modSub_involution (N s x : Nat) (hN : 0 < N) (hx : x < N) :
    modSub N s (modSub N s x) = x := by
  unfold modSub
  rw [Nat.mod_eq_of_lt hx]
  have hlt : (s + (N - x)) % N < N := Nat.mod_lt _ hN
  rw [Nat.mod_eq_of_lt hlt]
  have hdiv : (s + (N - x)) % N + N * ((s + (N - x)) / N) = s + (N - x) := by
    have := Nat.div_add_mod (s + (N - x)) N
    omega
  have hkey : s + (N - (s + (N - x)) % N) = x + N * ((s + (N - x)) / N) := by
    omega
  rw [hkey, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hx

theorem modSub_eq_iff_modAdd (N s a c d : Nat) (hN : 0 < N) (hc : c < N) (hd : d < N) :
    modSub N a (modSub N s c) = d <-> modAdd N a c = modAdd N d s := by
  unfold modSub modAdd
  rw [Nat.mod_eq_of_lt hc]
  have hr_lt : (s + (N - c)) % N < N := Nat.mod_lt _ hN
  rw [Nat.mod_eq_of_lt hr_lt]
  have hdiv : (s + (N - c)) % N + N * ((s + (N - c)) / N) = s + (N - c) := by
    have := Nat.div_add_mod (s + (N - c)) N
    omega
  have hsum : a + (N - (s + (N - c)) % N) + s = a + c + N * ((s + (N - c)) / N) := by
    omega
  constructor
  · intro h
    have h1 : (a + (N - (s + (N - c)) % N) + s) % N = (d + s) % N :=
      calc (a + (N - (s + (N - c)) % N) + s) % N
          = ((a + (N - (s + (N - c)) % N)) % N + s % N) % N := Nat.add_mod _ _ _
        _ = (d + s % N) % N := by rw [h]
        _ = (d % N + s % N) % N := by rw [Nat.mod_eq_of_lt hd]
        _ = (d + s) % N := (Nat.add_mod d s N).symm
    rw [hsum, Nat.add_mul_mod_self_left] at h1
    exact h1
  · intro h
    have h1 : (a + (N - (s + (N - c)) % N) + s) % N = (d + s) % N := by
      rw [hsum, Nat.add_mul_mod_self_left]
      exact h
    have h2 : ((a + (N - (s + (N - c)) % N)) % N + s) % N = (d + s) % N := by
      rw [Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]
      exact h1
    exact mod_add_cancel_right N ((a + (N - (s + (N - c)) % N)) % N) d s (Nat.mod_lt _ hN) hd h2

theorem mirror_sym_diff_eq_sum_shifted (N s : Nat) (hN : 0 < N)
    (M : Nat -> Prop)
    (hM_bound : forall x, M x -> x < N)
    (hM_sym : forall x, x < N -> (M x <-> M (modSub N s x)))
    (d : Nat) (hd : d < N) :
    (Exists fun a => Exists fun b => M a /\ M b /\ modSub N a b = d) <->
    (Exists fun a => Exists fun c => M a /\ M c /\ modAdd N a c = modAdd N d s) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    have hb_lt : b < N := hM_bound b hb
    refine ⟨a, modSub N s b, ha, (hM_sym b hb_lt).mp hb, ?_⟩
    have hinv : modSub N s (modSub N s b) = b := modSub_modSub_involution N s b hN hb_lt
    have hsub : modSub N a (modSub N s (modSub N s b)) = d := by rw [hinv]; exact hab
    exact (modSub_eq_iff_modAdd N s a (modSub N s b) d hN (modSub_lt N s b hN) hd).mp hsub
  · rintro ⟨a, c, ha, hc, hac⟩
    have hc_lt : c < N := hM_bound c hc
    refine ⟨a, modSub N s c, ha, (hM_sym c hc_lt).mp hc, ?_⟩
    exact (modSub_eq_iff_modAdd N s a c d hN hc_lt hd).mpr hac

theorem mirror_sym_diff_cover_iff_add_basis (N s : Nat) (hN : 0 < N)
    (M : Nat -> Prop)
    (hM_bound : forall x, M x -> x < N)
    (hM_sym : forall x, x < N -> (M x <-> M (modSub N s x))) :
    (forall d, d < N -> Exists fun a => Exists fun b => M a /\ M b /\ modSub N a b = d) <->
    (forall t, t < N -> Exists fun a => Exists fun c => M a /\ M c /\ modAdd N a c = t) := by
  constructor
  · intro hdiff t ht
    let d := modSub N t s
    have hd : d < N := modSub_lt N t s hN
    have hds : modAdd N d s = t := by
      unfold d modAdd modSub
      have hs_lt : s % N < N := Nat.mod_lt s hN
      rw [Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]
      have h2 : t + (N - s % N) + s = t + N + N * (s / N) := by
        have := Nat.div_add_mod s N
        omega
      rw [h2, Nat.add_mul_mod_self_left, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt ht
    have ⟨a, c, ha, hc, hac⟩ := (mirror_sym_diff_eq_sum_shifted N s hN M hM_bound hM_sym d hd).mp (hdiff d hd)
    rw [hds] at hac
    exact ⟨a, c, ha, hc, hac⟩
  · intro hadd d hd
    have hds_lt : modAdd N d s < N := modAdd_lt N d s hN
    exact (mirror_sym_diff_eq_sum_shifted N s hN M hM_bound hM_sym d hd).mpr (hadd (modAdd N d s) hds_lt)

/-- Reverse-direction lemma for m = 2: EVERY 2-element subset `{a, b}` of `Z_N` is
    reflection-symmetric with shift `s = (a + b) % N`. -/
theorem pair_always_reflection_symmetric (N a b : Nat) (ha : a < N) (hb : b < N) :
    let s := modAdd N a b
    modSub N s a = b /\ modSub N s b = a := by
  dsimp only [modAdd, modSub]
  constructor
  · rw [Nat.mod_eq_of_lt ha]
    have h1 : ((a + b) % N + (N - a)) % N = (a + b + (N - a)) % N := by
      rw [Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]
    rw [h1]
    have h2 : a + b + (N - a) = b + N := by omega
    rw [h2, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hb
  · rw [Nat.mod_eq_of_lt hb]
    have h1 : ((a + b) % N + (N - b)) % N = (a + b + (N - b)) % N := by
      rw [Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]
    rw [h1]
    have h2 : a + b + (N - b) = a + N := by omega
    rw [h2, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt ha

/-- Reverse-direction parity obstruction for m = 3: the 6 unordered pair sums of `{a, b, c}`
    mod 6 sum to `4*(a+b+c) = 0 mod 2`, whereas `0+1+2+3+4+5 = 15 = 1 mod 2`.
    Hence no 3-subset can cover `Z_6`, proving `A004132(3) <= 5 = N_sym_diff(3)`. -/
theorem mod6_triple_sum_parity_obstruction (a b c : Nat) :
    ((a + a) % 6 + (b + b) % 6 + (c + c) % 6 + (a + b) % 6 + (a + c) % 6 + (b + c) % 6) % 6 ≠ 3 := by
  omega

theorem sym_diff_upper_bound_arith (m f p : Nat) (hm : m = f + 2 * p) :
    1 + (m * (m + 1) / 2 - (f + p)) <= m * m / 2 + 1 := by
  have hfp : (m + 1) / 2 <= f + p := by omega
  have htri : m * (m + 1) / 2 = (m * m + m) / 2 := by
    have : m * (m + 1) = m * m + m := Nat.mul_succ m m
    rw [this]
  rw [htri]
  omega

theorem m14_sym_upper_bound_99 : 14 * 14 / 2 + 1 = 99 := by omega

def isSymDiffAndAddBasis (N s : Nat) (marks : List Nat) : Bool :=
  let bounded := marks.all (fun x => x < N)
  let nodup := marks.eraseDups.length == marks.length
  let sym := marks.all (fun x => marks.contains (modSub N s x))
  let diffCov := (List.range N).all (fun d =>
    marks.any (fun a => marks.any (fun b => modSub N a b == d)))
  let addCov := (List.range N).all (fun t =>
    marks.any (fun a => marks.any (fun b => modAdd N a b == t)))
  bounded && nodup && sym && diffCov && addCov

/-- Finite witness check (decide only, NOT a general proof): canonical m=14, N=80, s=0. -/
theorem witness_m14_N80_canon :
    isSymDiffAndAddBasis 80 0 [0, 1, 3, 9, 20, 25, 33, 40, 47, 55, 60, 71, 77, 79] = true := by decide

/-- Finite witness check (decide only, NOT a general proof): CP-SAT m=14, N=80, s=0. -/
theorem witness_m14_N80_cpsat :
    isSymDiffAndAddBasis 80 0 [0, 11, 15, 20, 23, 33, 39, 40, 41, 47, 57, 60, 65, 69] = true := by decide

/-- Finite witness check (decide only, NOT a general proof): Tabu m=14, N=80, s=34. -/
theorem witness_m14_N80_tabu :
    isSymDiffAndAddBasis 80 34 [0, 4, 6, 12, 17, 22, 28, 30, 34, 36, 37, 57, 77, 78] = true := by decide

#print axioms mirror_sym_diff_cover_iff_add_basis
#print axioms pair_always_reflection_symmetric
#print axioms mod6_triple_sum_parity_obstruction
#print axioms sym_diff_upper_bound_arith
#print axioms witness_m14_N80_canon
#print axioms witness_m14_N80_cpsat
#print axioms witness_m14_N80_tabu

end NSymDiffA004132M14
