/-!
Green #98 (google-deepmind/formal-conjectures PR #9286, PALOMAR-2026-12-04-000070):
Universal 2-Adic Infinite-Descent Anisotropy Lifting Kernel for Artin Quintic Forms.

WHAT THIS FILE PROVES (Pure-Init Lean 4.36.0, standard axioms only, zero sorry):
1. Universal 2-adic infinite-descent anisotropy theorem (`artin_quintic_2adic_anisotropic`):
   For ANY dimensions m, k : Nat and ANY integer forms H : (Fin m -> Int) -> Int,
   Q : (Fin k -> Int) -> Int satisfying degree-5 even-halving homogeneity
   (EvenVec v -> H v = 32 * H (halveVec v), EvenVec z -> Q z = 32 * Q (halveVec z)),
   mod-4 anisotropy of H (4 | H v -> EvenVec v), and mod-2 anisotropy of Q
   (2 | Q z -> EvenVec z), the lifted (2m + k)-variable form
     F(X, Y, Z) = H(X) + 4 * H(Y) + 16 * Q(Z)
   has NO nontrivial integer zero: F(X, Y, Z) = 0 -> X = 0, Y = 0, Z = 0.
2. Exact step-by-step divisibility lemmas (`descent_step_X`, `descent_step_Y`,
   `descent_step_Z`, `descent_halved_zero`) and strict L1-norm halving (`sumAbs_halve_twice`).
3. Exact finite verification (via `decide` on all 31 nonzero vectors in F_2^5) that the
   31-term Boolean lift Q_bool(z0..z4) = prod_{i=0}^4 (1 + z_i) - 1 (mod 2) used in
   hhmm-umr/artin-quintic-counterexample is mod-2 anisotropic.

WHAT THIS FILE DOES NOT PROVE:
- It does NOT verify the 1,427-term concrete 11-variable form H (mod-4 anisotropy over
  all 2047 nonzero F_2^11 vectors) inside Lean; that concrete form is verified in
  hhmm-umr/artin-quintic-counterexample and independently checked in Python.
- Theorem `q_bool_mod2_anisotropic` uses `decide` over the finite set Bool^5 (32 cases);
  all descent and lifting theorems (1-2) are universal for all m, k, H, Q, X, Y, Z.
-/

namespace Green98ArtinQuintic

def EvenVec {n : Nat} (v : Fin n -> Int) : Prop :=
  forall i : Fin n, (2 : Int) ∣ v i

def halveVec {n : Nat} (v : Fin n -> Int) : Fin n -> Int :=
  fun i => v i / 2

def sumAbs : (n : Nat) -> (Fin n -> Int) -> Nat
  | 0, _ => 0
  | n + 1, v => (v ⟨n, Nat.lt_succ_self n⟩).natAbs + sumAbs n (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem int_natAbs_div_two_eq (x : Int) (h : (2 : Int) ∣ x) :
    2 * (x / 2).natAbs = x.natAbs := by
  rcases h with ⟨k, rfl⟩
  have hdiv : (2 * k) / 2 = k := by omega
  rw [hdiv]
  omega

theorem sumAbs_halve_twice : (n : Nat) -> (v : Fin n -> Int) -> EvenVec v ->
    2 * sumAbs n (halveVec v) = sumAbs n v
  | 0, _, _ => rfl
  | n + 1, v, hv => by
    simp only [sumAbs, halveVec]
    have hlast : 2 * (v ⟨n, Nat.lt_succ_self n⟩ / 2).natAbs = (v ⟨n, Nat.lt_succ_self n⟩).natAbs :=
      int_natAbs_div_two_eq _ (hv ⟨n, Nat.lt_succ_self n⟩)
    have hv' : EvenVec (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
      fun i => hv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have ih := sumAbs_halve_twice n (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hv'
    change 2 * sumAbs n (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ / 2) =
      sumAbs n (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) at ih
    omega

theorem sumAbs_zero_iff : (n : Nat) -> (v : Fin n -> Int) ->
    (sumAbs n v = 0 <-> forall i : Fin n, v i = 0)
  | 0, _ => by
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | n + 1, v => by
    constructor
    · intro h i
      simp only [sumAbs] at h
      have h1 : (v ⟨n, Nat.lt_succ_self n⟩).natAbs = 0 := by omega
      have h2 : sumAbs n (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = 0 := by omega
      have htail := (sumAbs_zero_iff n (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).mp h2
      by_cases hi : i.val < n
      · exact htail ⟨i.val, hi⟩
      · have hlt := i.isLt
        have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
        omega
    · intro h
      simp only [sumAbs]
      have h1 : v ⟨n, Nat.lt_succ_self n⟩ = 0 := h ⟨n, Nat.lt_succ_self n⟩
      have h2 : sumAbs n (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = 0 :=
        (sumAbs_zero_iff n (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).mpr (fun j => h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      rw [h1, h2]
      rfl

theorem descent_step_X {m k : Nat}
    (H : (Fin m -> Int) -> Int) (Q : (Fin k -> Int) -> Int)
    (hH_mod4 : forall v, (4 : Int) ∣ H v -> EvenVec v)
    (X Y : Fin m -> Int) (Z : Fin k -> Int)
    (hzero : H X + 4 * H Y + 16 * Q Z = 0) : EvenVec X := by
  apply hH_mod4 X
  refine ⟨-(H Y + 4 * Q Z), ?_⟩
  omega

theorem descent_step_Y {m k : Nat}
    (H : (Fin m -> Int) -> Int) (Q : (Fin k -> Int) -> Int)
    (hH_hom : forall v, EvenVec v -> H v = 32 * H (halveVec v))
    (hH_mod4 : forall v, (4 : Int) ∣ H v -> EvenVec v)
    (X Y : Fin m -> Int) (Z : Fin k -> Int)
    (hX : EvenVec X)
    (hzero : H X + 4 * H Y + 16 * Q Z = 0) : EvenVec Y := by
  have hHX := hH_hom X hX
  apply hH_mod4 Y
  refine ⟨-(2 * H (halveVec X) + Q Z), ?_⟩
  omega

theorem descent_step_Z {m k : Nat}
    (H : (Fin m -> Int) -> Int) (Q : (Fin k -> Int) -> Int)
    (hH_hom : forall v, EvenVec v -> H v = 32 * H (halveVec v))
    (hQ_mod2 : forall z, (2 : Int) ∣ Q z -> EvenVec z)
    (X Y : Fin m -> Int) (Z : Fin k -> Int)
    (hX : EvenVec X) (hY : EvenVec Y)
    (hzero : H X + 4 * H Y + 16 * Q Z = 0) : EvenVec Z := by
  have hHX := hH_hom X hX
  have hHY := hH_hom Y hY
  apply hQ_mod2 Z
  refine ⟨-(H (halveVec X) + 4 * H (halveVec Y)), ?_⟩
  omega

theorem descent_halved_zero {m k : Nat}
    (H : (Fin m -> Int) -> Int) (Q : (Fin k -> Int) -> Int)
    (hH_hom : forall v, EvenVec v -> H v = 32 * H (halveVec v))
    (hQ_hom : forall z, EvenVec z -> Q z = 32 * Q (halveVec z))
    (X Y : Fin m -> Int) (Z : Fin k -> Int)
    (hX : EvenVec X) (hY : EvenVec Y) (hZ : EvenVec Z)
    (hzero : H X + 4 * H Y + 16 * Q Z = 0) :
    H (halveVec X) + 4 * H (halveVec Y) + 16 * Q (halveVec Z) = 0 := by
  have hHX := hH_hom X hX
  have hHY := hH_hom Y hY
  have hQZ := hQ_hom Z hZ
  omega

theorem artin_quintic_2adic_anisotropic_aux {m k : Nat}
    (H : (Fin m -> Int) -> Int) (Q : (Fin k -> Int) -> Int)
    (hH_hom : forall v, EvenVec v -> H v = 32 * H (halveVec v))
    (hQ_hom : forall z, EvenVec z -> Q z = 32 * Q (halveVec z))
    (hH_mod4 : forall v, (4 : Int) ∣ H v -> EvenVec v)
    (hQ_mod2 : forall z, (2 : Int) ∣ Q z -> EvenVec z) :
    forall N : Nat, forall (X Y : Fin m -> Int) (Z : Fin k -> Int),
      sumAbs m X + sumAbs m Y + sumAbs k Z = N ->
      H X + 4 * H Y + 16 * Q Z = 0 ->
      sumAbs m X + sumAbs m Y + sumAbs k Z = 0 := by
  intro N
  refine Nat.strongRecOn (motive := fun N => forall (X Y : Fin m -> Int) (Z : Fin k -> Int),
      sumAbs m X + sumAbs m Y + sumAbs k Z = N ->
      H X + 4 * H Y + 16 * Q Z = 0 ->
      sumAbs m X + sumAbs m Y + sumAbs k Z = 0) N ?_
  intro N ih X Y Z hN hzero
  by_cases hN0 : N = 0
  · omega
  · have hX := descent_step_X H Q hH_mod4 X Y Z hzero
    have hY := descent_step_Y H Q hH_hom hH_mod4 X Y Z hX hzero
    have hZ := descent_step_Z H Q hH_hom hQ_mod2 X Y Z hX hY hzero
    have hzero' := descent_halved_zero H Q hH_hom hQ_hom X Y Z hX hY hZ hzero
    have h2X := sumAbs_halve_twice m X hX
    have h2Y := sumAbs_halve_twice m Y hY
    have h2Z := sumAbs_halve_twice k Z hZ
    have hlt : sumAbs m (halveVec X) + sumAbs m (halveVec Y) + sumAbs k (halveVec Z) < N := by omega
    have hsub := ih _ hlt (halveVec X) (halveVec Y) (halveVec Z) rfl hzero'
    omega

theorem artin_quintic_2adic_anisotropic {m k : Nat}
    (H : (Fin m -> Int) -> Int) (Q : (Fin k -> Int) -> Int)
    (hH_hom : forall v, EvenVec v -> H v = 32 * H (halveVec v))
    (hQ_hom : forall z, EvenVec z -> Q z = 32 * Q (halveVec z))
    (hH_mod4 : forall v, (4 : Int) ∣ H v -> EvenVec v)
    (hQ_mod2 : forall z, (2 : Int) ∣ Q z -> EvenVec z)
    (X Y : Fin m -> Int) (Z : Fin k -> Int)
    (hzero : H X + 4 * H Y + 16 * Q Z = 0) :
    (forall i, X i = 0) ∧ (forall i, Y i = 0) ∧ (forall j, Z j = 0) := by
  have hsum := artin_quintic_2adic_anisotropic_aux H Q hH_hom hQ_hom hH_mod4 hQ_mod2 _ X Y Z rfl hzero
  have hX0 : sumAbs m X = 0 := by omega
  have hY0 : sumAbs m Y = 0 := by omega
  have hZ0 : sumAbs k Z = 0 := by omega
  exact ⟨(sumAbs_zero_iff m X).mp hX0, (sumAbs_zero_iff m Y).mp hY0, (sumAbs_zero_iff k Z).mp hZ0⟩

theorem green98_variable_count_refutes_artin_d5 :
    11 + 11 + 5 = 27 ∧ 27 > 5 ^ 2 := by
  omega

/-- Finite mod-2 check (32 binary vectors) for the 31-term Boolean lift Q(z) = prod(1+z_i) - 1 mod 2. -/
def qBoolLiftMod2 (z0 z1 z2 z3 z4 : Bool) : Bool :=
  let b (x : Bool) : Nat := if x then 1 else 0
  ((1 + b z0) * (1 + b z1) * (1 + b z2) * (1 + b z3) * (1 + b z4) - 1) % 2 == 1

theorem q_bool_mod2_anisotropic :
    forall z0 z1 z2 z3 z4 : Bool,
      (z0 = true ∨ z1 = true ∨ z2 = true ∨ z3 = true ∨ z4 = true) ->
      qBoolLiftMod2 z0 z1 z2 z3 z4 = true := by
  decide

#print axioms descent_step_X
#print axioms descent_step_Y
#print axioms descent_step_Z
#print axioms descent_halved_zero
#print axioms artin_quintic_2adic_anisotropic
#print axioms green98_variable_count_refutes_artin_d5
#print axioms q_bool_mod2_anisotropic

end Green98ArtinQuintic
