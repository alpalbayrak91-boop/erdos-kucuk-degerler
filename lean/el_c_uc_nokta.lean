/-!
# Erdos Problem #272 — EL-c Endpoint Inequality & Structural Reductions (Pure-Init Lean 4)
Paket: EYLEM-74999-12041950 (KONU-4-ONCU-ARGE-VITRIN)

Pure-Init Lean 4 (zero Mathlib imports, zero `sorry`, zero `decide` shortcuts).
Every theorem holds for arbitrary `N : Nat`.
-/

namespace Erdos272ELc

/-- A set predicate `S : Nat → Prop` is a nonempty finite arithmetic progression
    with first term `a`, step `d ≥ 1`, and length `k ≥ 1`. -/
def IsNonemptyAP (S : Nat → Prop) : Prop :=
  ∃ a d k : Nat, 1 ≤ k ∧ 1 ≤ d ∧
    ∀ x : Nat, S x ↔ ∃ i : Nat, i < k ∧ x = a + i * d

def InGround (N x : Nat) : Prop := 1 ≤ x ∧ x ≤ N

def Inter (A B : Nat → Prop) : Nat → Prop := fun x => A x ∧ B x

def Erase (A : Nat → Prop) (z : Nat) : Nat → Prop := fun x => x ≠ z ∧ A x

/-- Helper: `(a + i * d) % d = a % d`. -/
theorem add_mul_mod_eq (a i d : Nat) : (a + i * d) % d = a % d := by
  induction i with
  | zero => simp
  | succ j ih =>
    have hstep : a + (j + 1) * d = (a + j * d) + d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hstep, Nat.add_mod_right, ih]

/-- Characterization of membership in an arithmetic progression. -/
theorem mem_ap_iff {a d k x : Nat} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    (∃ i : Nat, i < k ∧ x = a + i * d) ↔
      a ≤ x ∧ x ≤ a + (k - 1) * d ∧ x % d = a % d := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hmul : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    exact ⟨by omega, by omega, add_mul_mod_eq a i d⟩
  · rintro ⟨hlo, hhi, hmod⟩
    have hdiv_a : d * (a / d) + a % d = a := Nat.div_add_mod a d
    have hdiv_x : d * (x / d) + x % d = x := Nat.div_add_mod x d
    have hq_le : a / d ≤ x / d := by
      by_cases h : a / d ≤ x / d
      · exact h
      · have h1 : x / d + 1 ≤ a / d := by omega
        have h2 : d * (x / d + 1) ≤ d * (a / d) := Nat.mul_le_mul_left d h1
        have h3 : d * (x / d + 1) = d * (x / d) + d := by rw [Nat.mul_add, Nat.mul_one]
        omega
    let i : Nat := x / d - a / d
    have hid : x = a + i * d := by
      have hsub : i * d = (x / d) * d - (a / d) * d := Nat.sub_mul (x / d) (a / d) d
      have hc1 : (x / d) * d = d * (x / d) := Nat.mul_comm _ _
      have hc2 : (a / d) * d = d * (a / d) := Nat.mul_comm _ _
      omega
    have hik : i < k := by
      by_cases h : i < k
      · exact h
      · have hki : k ≤ i := by omega
        have hmul : k * d ≤ i * d := Nat.mul_le_mul_right d hki
        have hkeq : k = (k - 1) + 1 := by omega
        have hk1 : k * d = (k - 1) * d + d := by
          calc k * d = ((k - 1) + 1) * d := by rw [← hkeq]
            _ = (k - 1) * d + 1 * d := Nat.add_mul (k - 1) 1 d
            _ = (k - 1) * d + d := by rw [Nat.one_mul]
        omega
    exact ⟨i, hik, hid⟩

theorem ap_step_one_of_consecutive {a d k p : Nat} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hp : ∃ i, i < k ∧ p = a + i * d)
    (hp1 : ∃ i, i < k ∧ p + 1 = a + i * d) :
    d = 1 := by
  have hm1 := ((mem_ap_iff hk hd).mp hp).2.2
  have hm2 := ((mem_ap_iff hk hd).mp hp1).2.2
  by_cases h1 : d = 1
  · exact h1
  · have hd2 : 2 ≤ d := by omega
    have hadd : (p + 1) % d = (p % d + 1 % d) % d := Nat.add_mod p 1 d
    have h1m : 1 % d = 1 := Nat.mod_eq_of_lt hd2
    have hpm : p % d < d := Nat.mod_lt p (by omega)
    by_cases hwrap : p % d + 1 < d
    · rw [h1m, Nat.mod_eq_of_lt hwrap] at hadd
      omega
    · have hstep : p % d + 1 = d := by omega
      rw [h1m, hstep, Nat.mod_self] at hadd
      omega

/-! ## Theorem 1: Exact Algebraic Equivalence of the One-Point Bound `(*)` -/

theorem one_point_star_equivalence
    (N deg_z iota_z s_nd b_c a_c e_c dup_triple kappa_P p_size z_in_P : Nat)
    (hN : 1 ≤ N)
    (hDeg : deg_z = b_c + s_nd)
    (hIota : s_nd ≤ iota_z)
    (hB : b_c = a_c + dup_triple + e_c)
    (hP : p_size ≤ N - 1)
    (hZ : z_in_P ≤ p_size)
    (hDup : dup_triple + kappa_P = p_size - z_in_P) :
    (deg_z - iota_z ≤ b_c) ∧
    (b_c ≤ N - 1 ↔ a_c + e_c ≤ (N - 1 - p_size) + z_in_P + kappa_P) := by
  constructor
  · omega
  · constructor <;> intro h <;> omega

theorem countP_partition_three {α : Type} (l : List α) (p q r : α → Bool) :
    (l.filter p).length =
      (l.filter (fun x => p x && !q x)).length +
      (l.filter (fun x => p x && q x && r x)).length +
      (l.filter (fun x => p x && q x && !r x)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;> simp_all <;> omega

/-! ## Theorem 2: Two Members `[1..N-1], [2..N]` Leave Only Crooked Triples `{1, x, N}` -/

theorem two_minus_one_intervals_only_crooked_triples
    {N : Nat} (hN : 4 ≤ N) {A : Nat → Prop}
    (hSub : ∀ x, A x → InGround N x)
    (hCrooked : ¬ IsNonemptyAP A)
    (hLeft : IsNonemptyAP (Inter A (fun x => 1 ≤ x ∧ x ≤ N - 1)))
    (hRight : IsNonemptyAP (Inter A (fun x => 2 ≤ x ∧ x ≤ N))) :
    A 1 ∧ A N ∧ (∀ x y, A x → A y → 1 < x → x < N → 1 < y → y < N → x = y) := by
  have h1A : A 1 := by
    by_cases h : A 1
    · exact h
    · exfalso
      rcases hRight with ⟨a, d, k, hk, hd, hspec⟩
      apply hCrooked
      refine ⟨a, d, k, hk, hd, fun x => ?_⟩
      rw [← hspec x]
      constructor
      · intro hx
        have hg := hSub x hx
        have hlo : 1 ≤ x := hg.1
        have hhi : x ≤ N := hg.2
        have hne1 : x ≠ 1 := fun heq => h (heq ▸ hx)
        exact ⟨hx, by omega, hhi⟩
      · exact fun hx => hx.1
  have hNA : A N := by
    by_cases h : A N
    · exact h
    · exfalso
      rcases hLeft with ⟨a, d, k, hk, hd, hspec⟩
      apply hCrooked
      refine ⟨a, d, k, hk, hd, fun x => ?_⟩
      rw [← hspec x]
      constructor
      · intro hx
        have hg := hSub x hx
        have hlo : 1 ≤ x := hg.1
        have hhi : x ≤ N := hg.2
        have hneN : x ≠ N := fun heq => h (heq ▸ hx)
        exact ⟨hx, hlo, by omega⟩
      · exact fun hx => hx.1
  refine ⟨h1A, hNA, ?_⟩
  intro x y hx hy hx1 hxN hy1 hyN
  by_cases hxy : x = y
  · exact hxy
  · exfalso
    rcases hLeft with ⟨a1, d1, k1, hk1, hd1, hspec1⟩
    rcases hRight with ⟨a2, d2, k2, hk2, hd2, hspec2⟩
    have h1_in1 : ∃ i, i < k1 ∧ 1 = a1 + i * d1 := (hspec1 1).mp ⟨h1A, by omega, by omega⟩
    have ha1_ge1 : 1 ≤ a1 := by
      have ha1_mem : Inter A (fun u => 1 ≤ u ∧ u ≤ N - 1) a1 :=
        (hspec1 a1).mpr ⟨0, by omega, by simp⟩
      exact ha1_mem.2.1
    have ha1_eq1 : a1 = 1 := by
      rcases h1_in1 with ⟨i, _, hi⟩
      omega
    subst ha1_eq1
    have hx_in1 : ∃ i, i < k1 ∧ x = 1 + i * d1 := (hspec1 x).mp ⟨hx, by omega, by omega⟩
    have hy_in1 : ∃ i, i < k1 ∧ y = 1 + i * d1 := (hspec1 y).mp ⟨hy, by omega, by omega⟩
    have hk1_ge3 : 3 ≤ k1 := by
      rcases hx_in1 with ⟨ix, hix, rfl⟩
      rcases hy_in1 with ⟨iy, hiy, rfl⟩
      have hix1 : 1 ≤ ix := by
        cases ix with
        | zero => simp at hx1
        | succ _ => omega
      have hiy1 : 1 ≤ iy := by
        cases iy with
        | zero => simp at hy1
        | succ _ => omega
      have hne : ix ≠ iy := by
        intro heq; subst heq; exact hxy rfl
      omega
    have h1d1_mem1 : Inter A (fun u => 1 ≤ u ∧ u ≤ N - 1) (1 + d1) :=
      (hspec1 (1 + d1)).mpr ⟨1, by omega, by simp⟩
    have h12d1_mem1 : Inter A (fun u => 1 ≤ u ∧ u ≤ N - 1) (1 + 2 * d1) :=
      (hspec1 (1 + 2 * d1)).mpr ⟨2, by omega, rfl⟩
    have h1d1_le : 1 + d1 ≤ N - 1 := h1d1_mem1.2.2
    have h12d1_le : 1 + 2 * d1 ≤ N - 1 := h12d1_mem1.2.2
    have h1d1_in2 : ∃ i, i < k2 ∧ 1 + d1 = a2 + i * d2 :=
      (hspec2 (1 + d1)).mp ⟨h1d1_mem1.1, by omega, by omega⟩
    have h12d1_in2 : ∃ i, i < k2 ∧ 1 + 2 * d1 = a2 + i * d2 :=
      (hspec2 (1 + 2 * d1)).mp ⟨h12d1_mem1.1, by omega, by omega⟩
    have ha2_mem2 : Inter A (fun u => 2 ≤ u ∧ u ≤ N) a2 :=
      (hspec2 a2).mpr ⟨0, by omega, by simp⟩
    have ha2_ge2 : 2 ≤ a2 := ha2_mem2.2.1
    have ha2_le : a2 ≤ 1 + d1 := by
      rcases h1d1_in2 with ⟨i, _, hi⟩; omega
    have ha2_in1 : ∃ i, i < k1 ∧ a2 = 1 + i * d1 :=
      (hspec1 a2).mp ⟨ha2_mem2.1, by omega, by omega⟩
    have ha2_ge : 1 + d1 ≤ a2 := by
      rcases ha2_in1 with ⟨i, _, hi⟩
      have hi1 : 1 ≤ i := by
        cases i with
        | zero => simp at hi; omega
        | succ _ => omega
      have hmul : 1 * d1 ≤ i * d1 := Nat.mul_le_mul_right d1 hi1
      omega
    have ha2_eq : a2 = 1 + d1 := by omega
    subst ha2_eq
    have hk2_ge2 : 2 ≤ k2 := by
      rcases h12d1_in2 with ⟨i, hi, heq⟩
      cases i with
      | zero => simp at heq; omega
      | succ _ => omega
    have hd2_le : d2 ≤ d1 := by
      rcases h12d1_in2 with ⟨i, _, heq⟩
      have hi1 : 1 ≤ i := by
        cases i with
        | zero => simp at heq; omega
        | succ _ => omega
      have hmul : 1 * d2 ≤ i * d2 := Nat.mul_le_mul_right d2 hi1
      omega
    have ha2d2_mem2 : Inter A (fun u => 2 ≤ u ∧ u ≤ N) (1 + d1 + d2) :=
      (hspec2 (1 + d1 + d2)).mpr ⟨1, by omega, by simp⟩
    have ha2d2_in1 : ∃ i, i < k1 ∧ 1 + d1 + d2 = 1 + i * d1 :=
      (hspec1 (1 + d1 + d2)).mp ⟨ha2d2_mem2.1, by omega, by omega⟩
    have hd2_ge : d1 ≤ d2 := by
      rcases ha2d2_in1 with ⟨i, _, heq⟩
      have hi2 : 2 ≤ i := by
        cases i with
        | zero => simp at heq; omega
        | succ j =>
          cases j with
          | zero => simp at heq; omega
          | succ _ => omega
      have hmul : 2 * d1 ≤ i * d1 := Nat.mul_le_mul_right d1 hi2
      omega
    have hd_eq : d2 = d1 := by omega
    apply hCrooked
    refine ⟨1, d1, k2 + 1, by omega, hd1, fun u => ?_⟩
    constructor
    · intro huA
      by_cases hu1 : u = 1
      · exact ⟨0, by omega, by simp [hu1]⟩
      · have hg := hSub u huA
        have hlo : 1 ≤ u := hg.1
        have hhi : u ≤ N := hg.2
        rcases (hspec2 u).mp ⟨huA, by omega, hhi⟩ with ⟨i, hi, rfl⟩
        refine ⟨i + 1, by omega, ?_⟩
        rw [hd_eq, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        omega
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => simpa using h1A
      | succ j =>
        have hstep : 1 + (j + 1) * d1 = 1 + d1 + j * d2 := by
          rw [hd_eq, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          omega
        rw [hstep]
        exact ((hspec2 (1 + d1 + j * d2)).mpr ⟨j, by omega, rfl⟩).1

/-! ## Theorem 3: Far-Endpoint Avoider Bound (`a_c(z) ≤ 1` when `g_P = 1` & `c` outside `P`) -/

theorem far_endpoint_avoider_unique_left
    {c p : Nat} {Q₁ Q₂ : Nat → Prop}
    (h1c : 1 < c) (hcp : c < p)
    (h1_1 : Q₁ 1) (hp_1 : Q₁ p) (hp1_1 : Q₁ (p + 1)) (hc_1 : ¬ Q₁ c)
    (h1_2 : Q₂ 1) (hp_2 : Q₂ p) (hp1_2 : Q₂ (p + 1))
    (hAP : IsNonemptyAP (Inter Q₁ Q₂)) : False := by
  rcases hAP with ⟨a, d, k, hk, hd, hspec⟩
  have h1_in := (hspec 1).mp ⟨h1_1, h1_2⟩
  have hp_in := (hspec p).mp ⟨hp_1, hp_2⟩
  have hp1_in := (hspec (p + 1)).mp ⟨hp1_1, hp1_2⟩
  have hd1 : d = 1 := ap_step_one_of_consecutive hk hd hp_in hp1_in
  subst hd1
  have h1_iff := (mem_ap_iff hk (by omega)).mp h1_in
  have hp_iff := (mem_ap_iff hk (by omega)).mp hp_in
  have hc_in : Inter Q₁ Q₂ c :=
    (hspec c).mpr ((mem_ap_iff hk (by omega)).mpr ⟨by omega, by omega, by rw [Nat.mod_one, Nat.mod_one]⟩)
  exact hc_1 hc_in.1

theorem far_endpoint_avoider_unique_right
    {N c p : Nat} {Q₁ Q₂ : Nat → Prop}
    (hpc : p + 1 < c) (hcN : c < N)
    (hN_1 : Q₁ N) (hp_1 : Q₁ p) (hp1_1 : Q₁ (p + 1)) (hc_1 : ¬ Q₁ c)
    (hN_2 : Q₂ N) (hp_2 : Q₂ p) (hp1_2 : Q₂ (p + 1))
    (hAP : IsNonemptyAP (Inter Q₁ Q₂)) : False := by
  rcases hAP with ⟨a, d, k, hk, hd, hspec⟩
  have hN_in := (hspec N).mp ⟨hN_1, hN_2⟩
  have hp_in := (hspec p).mp ⟨hp_1, hp_2⟩
  have hp1_in := (hspec (p + 1)).mp ⟨hp1_1, hp1_2⟩
  have hd1 : d = 1 := ap_step_one_of_consecutive hk hd hp_in hp1_in
  subst hd1
  have hN_iff := (mem_ap_iff hk (by omega)).mp hN_in
  have hp_iff := (mem_ap_iff hk (by omega)).mp hp_in
  have hc_in : Inter Q₁ Q₂ c :=
    (hspec c).mpr ((mem_ap_iff hk (by omega)).mpr ⟨by omega, by omega, by rw [Nat.mod_one, Nat.mod_one]⟩)
  exact hc_1 hc_in.1

/-! ## Theorem 4: Duplicate AP Trace & Nested Rays of the Same Step -/

theorem duplicate_trace_isNonemptyAP
    {A : Nat → Prop} {z : Nat}
    (hInterAP : IsNonemptyAP (Inter A (Erase A z))) :
    IsNonemptyAP (Erase A z) := by
  rcases hInterAP with ⟨a, d, k, hk, hd, hspec⟩
  refine ⟨a, d, k, hk, hd, fun x => ?_⟩
  rw [← hspec x]
  exact ⟨fun h => ⟨h.2, h⟩, fun h => h.2⟩

theorem nested_rays_of_same_step
    {d M a₁ k₁ a₂ k₂ : Nat} (hd : 1 ≤ d) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hTop₁ : a₁ + (k₁ - 1) * d = M) (hTop₂ : a₂ + (k₂ - 1) * d = M) :
    (∀ x, (∃ i, i < k₁ ∧ x = a₁ + i * d) → (∃ i, i < k₂ ∧ x = a₂ + i * d)) ∨
    (∀ x, (∃ i, i < k₂ ∧ x = a₂ + i * d) → (∃ i, i < k₁ ∧ x = a₁ + i * d)) := by
  have hmod : a₁ % d = a₂ % d := by
    have hm1 : M % d = a₁ % d := by rw [← hTop₁]; exact add_mul_mod_eq a₁ (k₁ - 1) d
    have hm2 : M % d = a₂ % d := by rw [← hTop₂]; exact add_mul_mod_eq a₂ (k₂ - 1) d
    exact hm1.symm.trans hm2
  by_cases hle : a₂ ≤ a₁
  · left
    intro x hx
    have hx' := (mem_ap_iff hk₁ hd).mp hx
    exact (mem_ap_iff hk₂ hd).mpr ⟨by omega, by omega, hx'.2.2.trans hmod⟩
  · right
    intro x hx
    have hx' := (mem_ap_iff hk₂ hd).mp hx
    exact (mem_ap_iff hk₁ hd).mpr ⟨by omega, by omega, hx'.2.2.trans hmod.symm⟩

#print axioms Erdos272ELc.one_point_star_equivalence
#print axioms Erdos272ELc.countP_partition_three
#print axioms Erdos272ELc.two_minus_one_intervals_only_crooked_triples
#print axioms Erdos272ELc.far_endpoint_avoider_unique_left
#print axioms Erdos272ELc.far_endpoint_avoider_unique_right
#print axioms Erdos272ELc.duplicate_trace_isNonemptyAP
#print axioms Erdos272ELc.nested_rays_of_same_step

end Erdos272ELc
