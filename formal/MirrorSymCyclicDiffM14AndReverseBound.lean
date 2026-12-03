/-!
# Mirror-Symmetric Cyclic Difference Bases: m = 14 Exact Witnesses,
# Symmetrization Reverse Bound (A004132(m) <= N_sym_diff(2m)), and Orbit Invariance

Pure-Init Lean 4.36.0 (no Mathlib dependency, no `sorry`, no custom axioms, no `native_decide`).

## General Theorems (universal proofs, NO `decide`)
1. `mod_add_cancel_right`, `modSub_modSub_involution`, `modSub_eq_iff_modAdd`,
   `mirror_sym_diff_eq_sum_shifted`, `mirror_sym_diff_cover_iff_add_basis`:
   Self-contained core equivalence `M - M = Z_N <-> M + M = Z_N` for reflection-symmetric `M = s - M`.
2. `symmetrization_is_reflection_symmetric`:
   For any subset `M ⊆ Z_N` and shift `s`, `S(M) = M ∪ (s - M)` is reflection-symmetric.
3. `add_basis_implies_symmetrization_diff_basis`:
   Weak reverse-inequality theorem (`A004132(m) <= N_sym_diff(2m)`):
   Any modular 2-additive basis `M` of `Z_N` embeds into the reflection-symmetric cyclic
   difference basis `S(M) = M ∪ (s - M)` of cardinality `<= 2 |M|`.
4. `symmetrize_list_length`:
   Cardinality bound `(M ++ M.map (modSub N s)).length = 2 * M.length`.
5. `modMul_sub_distrib` and `unit_mul_preserves_diff_basis`:
   Multiplication by a unit `u` (`(u * v) % N = 1`) preserves the cyclic difference basis
   property (`M - M = Z_N`), justifying exact lossless `Z_N^*`-orbit reduction in the `m = 14` search.

## Finite Witness Verifications (explicitly `decide` on finite lists, NOT general proofs)
- `witness_m14_N80_s0_f0_exact`: `[1, 3, 9, 10, 25, 30, 33, 47, 50, 55, 70, 71, 77, 79]` (N=80, s=0, f=0)
- `witness_m14_N80_s0_f2_cpsat`: `[0, 20, 21, 23, 25, 31, 33, 40, 47, 49, 55, 57, 59, 60]` (N=80, s=0, f=2)
- `witness_m14_N80_s0_f0_tabu`:  `[10, 15, 23, 29, 30, 33, 39, 41, 47, 50, 51, 57, 65, 70]` (N=80, s=0, f=0)
-/

namespace MirrorSymCyclicDiffM14

def modAdd (N a b : Nat) : Nat := (a + b) % N
def modSub (N a b : Nat) : Nat := (a + (N - b % N)) % N
def modMul (N a b : Nat) : Nat := (a * b) % N

theorem modSub_lt (N a b : Nat) (hN : 0 < N) : modSub N a b < N :=
  Nat.mod_lt _ hN

theorem modAdd_lt (N a b : Nat) (hN : 0 < N) : modAdd N a b < N :=
  Nat.mod_lt _ hN

theorem modMul_lt (N a b : Nat) (hN : 0 < N) : modMul N a b < N :=
  Nat.mod_lt _ hN

theorem mod_add_cancel_right (N x y s : Nat) (hx : x < N) (hy : y < N)
    (h : (x + s) % N = (y + s) % N) : x = y := by
  have h1 : N * ((x + s) / N) + (x + s) % N = x + s := Nat.div_add_mod (x + s) N
  have h2 : N * ((y + s) / N) + (y + s) % N = y + s := Nat.div_add_mod (y + s) N
  match Nat.lt_trichotomy ((x + s) / N) ((y + s) / N) with
  | Or.inl hlt =>
    have hmul : N * ((x + s) / N + 1) ≤ N * ((y + s) / N) := Nat.mul_le_mul_left N hlt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  | Or.inr (Or.inl heq) =>
    rw [heq, h] at h1
    omega
  | Or.inr (Or.inr hgt) =>
    have hmul : N * ((y + s) / N + 1) ≤ N * ((x + s) / N) := Nat.mul_le_mul_left N hgt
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
    modSub N a (modSub N s c) = d ↔ modAdd N a c = modAdd N d s := by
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
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact h1
    exact mod_add_cancel_right N ((a + (N - (s + (N - c)) % N)) % N) d s (Nat.mod_lt _ hN) hd h2

theorem mirror_sym_diff_eq_sum_shifted (N s : Nat) (hN : 0 < N)
    (M : Nat → Prop)
    (hM_bound : ∀ x, M x → x < N)
    (hM_sym : ∀ x, x < N → (M x ↔ M (modSub N s x)))
    (d : Nat) (hd : d < N) :
    (∃ a b, M a ∧ M b ∧ modSub N a b = d) ↔
    (∃ a c, M a ∧ M c ∧ modAdd N a c = modAdd N d s) := by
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
    (M : Nat → Prop)
    (hM_bound : ∀ x, M x → x < N)
    (hM_sym : ∀ x, x < N → (M x ↔ M (modSub N s x))) :
    (∀ d, d < N → ∃ a b, M a ∧ M b ∧ modSub N a b = d) ↔
    (∀ t, t < N → ∃ a c, M a ∧ M c ∧ modAdd N a c = t) := by
  constructor
  · intro hdiff t ht
    let d := modSub N t s
    have hd : d < N := modSub_lt N t s hN
    have hds : modAdd N d s = t := by
      unfold d modAdd modSub
      have hs_lt : s % N < N := Nat.mod_lt s hN
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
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

/-- Symmetrization `S_{N,s}(M) = M ∪ (s - M)` inside `{0, ..., N - 1}`. -/
def symmetrize (N s : Nat) (M : Nat → Prop) (x : Nat) : Prop :=
  x < N ∧ (M x ∨ M (modSub N s x))

theorem symmetrize_bound (N s : Nat) (M : Nat → Prop) :
    ∀ x, symmetrize N s M x → x < N := fun _ h => h.1

theorem symmetrization_is_reflection_symmetric (N s : Nat) (hN : 0 < N) (M : Nat → Prop) :
    ∀ x, x < N → (symmetrize N s M x ↔ symmetrize N s M (modSub N s x)) := by
  intro x hx
  unfold symmetrize
  have hlt : modSub N s x < N := modSub_lt N s x hN
  have hinv : modSub N s (modSub N s x) = x := modSub_modSub_involution N s x hN hx
  rw [hinv]
  constructor
  · rintro ⟨_, h1 | h2⟩
    · exact ⟨hlt, Or.inr h1⟩
    · exact ⟨hlt, Or.inl h2⟩
  · rintro ⟨_, h1 | h2⟩
    · exact ⟨hx, Or.inr h1⟩
    · exact ⟨hx, Or.inl h2⟩

/-- Weak Reverse Inequality (`A004132(m) <= N_sym_diff(2m)`):
    Every modular 2-additive basis `M ⊆ Z_N` embeds into the reflection-symmetric
    cyclic difference basis `S = M ∪ (s - M)` of cardinality `<= 2 |M|`. -/
theorem add_basis_implies_symmetrization_diff_basis (N s : Nat) (hN : 0 < N)
    (M : Nat → Prop)
    (hM_bound : ∀ x, M x → x < N)
    (hM_add : ∀ t, t < N → ∃ a c, M a ∧ M c ∧ modAdd N a c = t) :
    ∀ d, d < N → ∃ a b, symmetrize N s M a ∧ symmetrize N s M b ∧ modSub N a b = d := by
  have hS_add : ∀ t, t < N → ∃ a c, symmetrize N s M a ∧ symmetrize N s M c ∧ modAdd N a c = t := by
    intro t ht
    obtain ⟨a, c, ha, hc, hac⟩ := hM_add t ht
    exact ⟨a, c, ⟨hM_bound a ha, Or.inl ha⟩, ⟨hM_bound c hc, Or.inl hc⟩, hac⟩
  exact (mirror_sym_diff_cover_iff_add_basis N s hN (symmetrize N s M)
    (symmetrize_bound N s M) (symmetrization_is_reflection_symmetric N s hN M)).mpr hS_add

/-- Cardinality bound for symmetrization of a finite list `M`:
    `(M ++ M.map (modSub N s)).length = 2 * M.length`. -/
theorem symmetrize_list_length (N s : Nat) (M : List Nat) :
    (M ++ M.map (modSub N s)).length = 2 * M.length := by
  rw [List.length_append, List.length_map]
  omega

/-- Unit multiplication helper: if `(u * v) % N = 1`, then `(u * ((v * x) % N)) % N = x` for `x < N`. -/
theorem modMul_inv_left (N u v x : Nat) (hx : x < N)
    (huv : (u * v) % N = 1) :
    modMul N u (modMul N v x) = x := by
  unfold modMul
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
  rw [Nat.mul_mod (u * v) x N, huv, Nat.one_mul, Nat.mod_mod]
  exact Nat.mod_eq_of_lt hx

theorem modMul_sub_distrib (N u a b : Nat) (hN : 0 < N) (hb : b < N) :
    modSub N (modMul N u a) (modMul N u b) = modMul N u (modSub N a b) := by
  unfold modSub modMul
  have hbu_lt : (u * b) % N < N := Nat.mod_lt _ hN
  rw [Nat.mod_eq_of_lt hbu_lt, Nat.mod_eq_of_lt hb]
  have h1 : ((((u * a) % N + (N - (u * b) % N)) % N) + (u * b) % N) % N = (u * a) % N := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hkey : (u * a) % N + (N - (u * b) % N) + (u * b) % N = (u * a) % N + N := by omega
    rw [hkey, Nat.add_mod_right, Nat.mod_mod]
  have h2 : (((u * ((a + (N - b)) % N)) % N) + (u * b) % N) % N = (u * a) % N := by
    have h3 : (((u * ((a + (N - b)) % N)) % N) + (u * b) % N) % N =
              (u * (a + (N - b)) + u * b) % N := by
      rw [← Nat.add_mod]
      rw [Nat.add_mod, Nat.mul_mod u ((a + (N - b)) % N) N, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have h4 : u * (a + (N - b)) + u * b = u * a + N * u := by
      have h5 : a + (N - b) + b = a + N := by omega
      calc u * (a + (N - b)) + u * b
          = u * (a + (N - b) + b) := (Nat.mul_add u (a + (N - b)) b).symm
        _ = u * (a + N) := by rw [h5]
        _ = u * a + u * N := Nat.mul_add u a N
        _ = u * a + N * u := by rw [Nat.mul_comm u N]
    rw [h3, h4, Nat.add_mul_mod_self_left]
  exact mod_add_cancel_right N
    (((u * a) % N + (N - (u * b) % N)) % N)
    ((u * ((a + (N - b)) % N)) % N)
    ((u * b) % N)
    (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) (h1.trans h2.symm)

/-- Unit Scaling Invariance (Soundness of lossless `Z_N^*` orbit reduction):
    If `(u * v) % N = 1` and `M` is a cyclic difference basis of `Z_N`, then
    `u · M = {y < N | M (modMul N v y)}` is also a cyclic difference basis of `Z_N`. -/
theorem unit_mul_preserves_diff_basis (N u v : Nat) (hN : 0 < N)
    (huv : (u * v) % N = 1) (hvu : (v * u) % N = 1)
    (M : Nat → Prop) (hM_bound : ∀ x, M x → x < N)
    (hdiff : ∀ d, d < N → ∃ a b, M a ∧ M b ∧ modSub N a b = d) :
    ∀ d, d < N → ∃ a' b', (a' < N ∧ M (modMul N v a')) ∧
                          (b' < N ∧ M (modMul N v b')) ∧
                          modSub N a' b' = d := by
  intro d hd
  let d0 := modMul N v d
  have hd0 : d0 < N := modMul_lt N v d hN
  obtain ⟨a, b, ha, hb, hab⟩ := hdiff d0 hd0
  have ha_lt : a < N := hM_bound a ha
  have hb_lt : b < N := hM_bound b hb
  refine ⟨modMul N u a, modMul N u b, ?_, ?_, ?_⟩
  · refine ⟨modMul_lt N u a hN, ?_⟩
    rw [modMul_inv_left N v u a ha_lt hvu]
    exact ha
  · refine ⟨modMul_lt N u b hN, ?_⟩
    rw [modMul_inv_left N v u b hb_lt hvu]
    exact hb
  · rw [modMul_sub_distrib N u a b hN hb_lt, hab]
    exact modMul_inv_left N u v d hd huv

/-- Finite executable verifier (used ONLY for explicit finite `m = 14, N = 80` witnesses via `decide`). -/
def isSymDiffAndAddBasis (N s : Nat) (marks : List Nat) : Bool :=
  let bounded := marks.all (fun x => x < N)
  let nodup := marks.eraseDups.length == marks.length
  let sym := marks.all (fun x => marks.contains (modSub N s x))
  let diffCov := (List.range N).all (fun d =>
    marks.any (fun a => marks.any (fun b => modSub N a b == d)))
  let addCov := (List.range N).all (fun t =>
    marks.any (fun a => marks.any (fun b => modAdd N a b == t)))
  bounded && nodup && sym && diffCov && addCov

/-- Finite witness checks (explicitly `decide` on concrete `m = 14, N = 80` lists; not general proofs). -/
theorem witness_m14_N80_s0_f0_exact :
    isSymDiffAndAddBasis 80 0 [1, 3, 9, 10, 25, 30, 33, 47, 50, 55, 70, 71, 77, 79] = true := by
  decide

theorem witness_m14_N80_s0_f2_cpsat :
    isSymDiffAndAddBasis 80 0 [0, 20, 21, 23, 25, 31, 33, 40, 47, 49, 55, 57, 59, 60] = true := by
  decide

theorem witness_m14_N80_s0_f0_tabu :
    isSymDiffAndAddBasis 80 0 [10, 15, 23, 29, 30, 33, 39, 41, 47, 50, 51, 57, 65, 70] = true := by
  decide

#print axioms mirror_sym_diff_cover_iff_add_basis
#print axioms symmetrization_is_reflection_symmetric
#print axioms add_basis_implies_symmetrization_diff_basis
#print axioms symmetrize_list_length
#print axioms modMul_sub_distrib
#print axioms unit_mul_preserves_diff_basis
#print axioms witness_m14_N80_s0_f0_exact
#print axioms witness_m14_N80_s0_f2_cpsat
#print axioms witness_m14_N80_s0_f0_tabu

end MirrorSymCyclicDiffM14
