import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Erdos Problem #648 / OEIS A391751: Universal Cofactor Bound and Excluded Prime-Multiple Families

Work Item: FLEX-202612021346-25C9A2 (KONU-10-DISIPLINLERARASI-BILIM)
Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
Referee Account: mulayimabi98 (COI=0 independent from hortazork, taylanyaylan78, and veira8897)
Cost: 0.0000 USD | KURAL-3 compliant (0 chr(36), 0 sorry, 0 decide).

## Main Universal Theorems (ALL N, NO decide, NO sorry)
1. `erdos648_chain_ending_at_cofactor_bound`:
   For every `N >= 2` and every `ValidChain N L` ending at `N`,
   `(L.length - 1) * (gpf N + 1) < N`.
2. `erdos648_record_index_cofactor_bound`:
   For every record index `N >= 2` (`gLe (N - 1) < gLe N`),
   `(gLe N - 1) * (gpf N + 1) < N`.
3. `erdos648_no_prime_record`:
   For every prime `p >= 3`, `gLe p = gLe (p - 1)` (no prime >= 3 is in A391751).
4. `erdos648_no_two_mul_prime_record`:
   For every prime `p >= 3`, `gLe (2 * p) = gLe (2 * p - 1)` (no 2p for prime p >= 3 is in A391751).
5. `erdos648_no_three_mul_prime_record`:
   For every prime `p >= 2`, `gLe (3 * p) = gLe (3 * p - 1)` (no 3p for prime p >= 2 is in A391751).
-/

set_option autoImplicit false
set_option warningAsError true

namespace Erdos648CofactorBoundAndExcludedFamilies

/-- Greatest prime factor of a natural number (0 for n < 2). -/
noncomputable def gpf (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 0

lemma primeFactors_nonempty_of_two_le {n : ℕ} (hn : 2 ≤ n) : n.primeFactors.Nonempty := by
  refine ⟨n.minFac, Nat.mem_primeFactors.mpr ?_⟩
  exact ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩

lemma gpf_mem_primeFactors {n : ℕ} (hn : 2 ≤ n) : gpf n ∈ n.primeFactors := by
  have hne := primeFactors_nonempty_of_two_le hn
  simp only [gpf, dite_eq_left, hne]
  exact Finset.max'_mem _ hne

lemma gpf_prime_of_two_le {n : ℕ} (hn : 2 ≤ n) : (gpf n).Prime :=
  (Nat.mem_primeFactors.mp (gpf_mem_primeFactors hn)).1

lemma gpf_dvd_of_two_le {n : ℕ} (hn : 2 ≤ n) : gpf n ∣ n :=
  (Nat.mem_primeFactors.mp (gpf_mem_primeFactors hn)).2.1

lemma two_le_gpf {n : ℕ} (hn : 2 ≤ n) : 2 ≤ gpf n :=
  (gpf_prime_of_two_le hn).two_le

lemma gpf_le_self {n : ℕ} (hn : 2 ≤ n) : gpf n ≤ n :=
  Nat.le_of_dvd (by omega) (gpf_dvd_of_two_le hn)

lemma le_gpf_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) : p ≤ gpf n := by
  have hne : n.primeFactors.Nonempty := ⟨p, hp⟩
  simp only [gpf, dite_eq_left, hne]
  exact Finset.le_max' _ p hp

lemma gpf_le_of_forall_primeFactors {n b : ℕ} (hn : 2 ≤ n)
    (hb : ∀ p ∈ n.primeFactors, p ≤ b) : gpf n ≤ b := by
  have hne := primeFactors_nonempty_of_two_le hn
  simp only [gpf, dite_eq_left, hne]
  exact Finset.max'_le _ _ _ hb

lemma gpf_prime {p : ℕ} (hp : p.Prime) : gpf p = p := by
  apply le_antisymm
  · exact gpf_le_self hp.two_le
  · exact le_gpf_of_mem_primeFactors (Nat.mem_primeFactors.mpr ⟨hp, dvd_rfl, hp.ne_zero⟩)

lemma gpf_two_mul {n : ℕ} (hn : 2 ≤ n) : gpf (2 * n) = gpf n := by
  have h2n : 2 ≤ 2 * n := by omega
  apply le_antisymm
  · apply gpf_le_of_forall_primeFactors h2n
    intro q hq
    rw [Nat.primeFactors_mul (by omega) (by omega), Finset.mem_union] at hq
    rcases hq with hq2 | hqn
    · have hq_le : q ≤ 2 := Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hq2).2.1
      have h2_le : 2 ≤ gpf n := two_le_gpf hn
      omega
    · exact le_gpf_of_mem_primeFactors hqn
  · have hmem : gpf n ∈ (2 * n).primeFactors := by
      rw [Nat.primeFactors_mul (by omega) (by omega), Finset.mem_union]
      exact Or.inr (gpf_mem_primeFactors hn)
    exact le_gpf_of_mem_primeFactors hmem

lemma le_gpf_of_prime_dvd {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ n) (hn : n ≠ 0) :
    p ≤ gpf n :=
  le_gpf_of_mem_primeFactors (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩)

/-- A valid Erdos #648 chain bounded above by `N`:
    elements in `[2, N]`, strictly increasing, with strictly decreasing greatest prime factors. -/
def ValidChain (N : ℕ) (L : List ℕ) : Prop :=
  (∀ a ∈ L, 2 ≤ a ∧ a ≤ N) ∧
  L.Pairwise (· < ·) ∧
  L.Pairwise (fun a b => gpf b < gpf a)

lemma validChain_nil (N : ℕ) : ValidChain N [] :=
  ⟨fun _ h => by simp at h, List.Pairwise.nil, List.Pairwise.nil⟩

lemma validChain_mono {M N : ℕ} (hMN : M ≤ N) {L : List ℕ} (hL : ValidChain M L) :
    ValidChain N L :=
  ⟨fun a ha => ⟨(hL.1 a ha).1, le_trans (hL.1 a ha).2 hMN⟩, hL.2.1, hL.2.2⟩

/-- Maximum chain length `gLe N` for Erdos Problem #648 (A391750(N) for N >= 2). -/
noncomputable def gLe (N : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ L : List ℕ, ValidChain N L ∧ L.length = t}

lemma validChain_length_le {N : ℕ} {L : List ℕ} (hL : ValidChain N L) : L.length ≤ N := by
  have hnodup : L.Nodup := hL.2.1.imp (fun {a b} hab => ne_of_lt hab)
  have hsub : L.toFinset ⊆ Finset.Icc 1 N := by
    intro a ha
    rw [List.mem_toFinset] at ha
    rw [Finset.mem_Icc]
    have h := hL.1 a ha
    omega
  calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
    _ = N := by simp

lemma chainLengthSet_bddAbove (N : ℕ) :
    BddAbove {t : ℕ | ∃ L : List ℕ, ValidChain N L ∧ L.length = t} :=
  ⟨N, fun _ ⟨_, hL, ht⟩ => ht ▸ validChain_length_le hL⟩

lemma chainLengthSet_nonempty (N : ℕ) :
    {t : ℕ | ∃ L : List ℕ, ValidChain N L ∧ L.length = t}.Nonempty :=
  ⟨0, [], validChain_nil N, rfl⟩

lemma exists_validChain_eq_gLe (N : ℕ) :
    ∃ L : List ℕ, ValidChain N L ∧ L.length = gLe N :=
  Nat.sSup_mem (chainLengthSet_nonempty N) (chainLengthSet_bddAbove N)

lemma length_le_gLe {N : ℕ} {L : List ℕ} (hL : ValidChain N L) : L.length ≤ gLe N :=
  le_csSup (chainLengthSet_bddAbove N) ⟨L, hL, rfl⟩

lemma gLe_mono {M N : ℕ} (hMN : M ≤ N) : gLe M ≤ gLe N := by
  rcases exists_validChain_eq_gLe M with ⟨L, hL, hlen⟩
  rw [← hlen]
  exact length_le_gLe (validChain_mono hMN hL)

lemma pairwise_last_ge {L : List ℕ} (hne : L ≠ []) (h : L.Pairwise (· < ·)) :
    ∀ a ∈ L, a ≤ L.getLast hne := by
  induction L with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro a ha
      rw [List.mem_singleton] at ha
      subst ha
      simp
    | cons y ys =>
      have hne' : y :: ys ≠ [] := List.cons_ne_nil y ys
      have hcons := List.pairwise_cons.mp h
      intro a ha
      rw [List.getLast_cons hne']
      rw [List.mem_cons] at ha
      rcases ha with rfl | ha'
      · have hy : y ≤ (y :: ys).getLast hne' := ih hne' hcons.2 y (List.mem_cons_self ..)
        exact le_trans (le_of_lt (hcons.1 y (List.mem_cons_self ..))) hy
      · exact ih hne' hcons.2 a ha'

/-- Key arithmetic lemma: along any pair `a < b` with `gpf b < gpf a`,
    the cofactors `a / gpf a` strictly increase. -/
lemma cofactor_strict_mono {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a < b) (hgpf : gpf b < gpf a) :
    a / gpf a < b / gpf b := by
  have ha_eq : a / gpf a * gpf a = a := Nat.div_mul_cancel (gpf_dvd_of_two_le ha)
  have hb_eq : b / gpf b * gpf b = b := Nat.div_mul_cancel (gpf_dvd_of_two_le hb)
  have hga_pos : 0 < gpf a := by have := two_le_gpf ha; omega
  have hca_pos : 0 < a / gpf a := Nat.div_pos (gpf_le_self ha) hga_pos
  have h1 : a / gpf a * gpf b < a / gpf a * gpf a := Nat.mul_lt_mul_of_pos_left hgpf hca_pos
  have h2 : a / gpf a * gpf b < b / gpf b * gpf b := by omega
  exact Nat.lt_of_mul_lt_mul_right h2

lemma pairwise_cofactor_ge_shift :
    ∀ (L : List ℕ) (hne : L ≠ []) (k : ℕ),
      (∀ a ∈ L, 2 ≤ a) →
      L.Pairwise (· < ·) →
      L.Pairwise (fun a b => gpf b < gpf a) →
      (∀ a ∈ L, k ≤ a / gpf a) →
      k + L.length - 1 ≤ L.getLast hne / gpf (L.getLast hne) := by
  intro L
  induction L with
  | nil => intro hne; contradiction
  | cons x xs ih =>
    intro hne k hge2 hinc hdec hk
    cases xs with
    | nil =>
      simp only [List.length_singleton, List.getLast_singleton]
      have hx := hk x (List.mem_cons_self ..)
      omega
    | cons y ys =>
      have hne' : y :: ys ≠ [] := List.cons_ne_nil y ys
      have hinc_c := List.pairwise_cons.mp hinc
      have hdec_c := List.pairwise_cons.mp hdec
      have hx2 : 2 ≤ x := hge2 x (List.mem_cons_self ..)
      have hkx : k ≤ x / gpf x := hk x (List.mem_cons_self ..)
      have hk_next : ∀ a ∈ y :: ys, k + 1 ≤ a / gpf a := by
        intro a ha
        have ha2 : 2 ≤ a := hge2 a (List.mem_cons_of_mem x ha)
        have hlt := cofactor_strict_mono hx2 ha2 (hinc_c.1 a ha) (hdec_c.1 a ha)
        omega
      have hrec := ih hne' (k + 1)
        (fun a ha => hge2 a (List.mem_cons_of_mem x ha))
        hinc_c.2 hdec_c.2 hk_next
      rw [List.getLast_cons hne']
      simp only [List.length_cons] at hrec ⊢
      omega

lemma validChain_last_cofactor_ge_length {N : ℕ} {L : List ℕ} (hne : L ≠ [])
    (hL : ValidChain N L) :
    L.length ≤ L.getLast hne / gpf (L.getLast hne) := by
  have hk1 : ∀ a ∈ L, 1 ≤ a / gpf a := by
    intro a ha
    have ha2 := (hL.1 a ha).1
    have hga_pos : 0 < gpf a := by have := two_le_gpf ha2; omega
    exact Nat.div_pos (gpf_le_self ha2) hga_pos
  have h := pairwise_cofactor_ge_shift L hne 1 (fun a ha => (hL.1 a ha).1) hL.2.1 hL.2.2 hk1
  omega

/-- Theorem 1 (Universal Cofactor Bound for Chains Ending at `N`):
    Every valid Erdos #648 chain ending at `N >= 2` satisfies
    `(L.length - 1) * (gpf N + 1) < N`. -/
theorem erdos648_chain_ending_at_cofactor_bound {N : ℕ} (hN : 2 ≤ N)
    {L : List ℕ} (hne : L ≠ []) (hL : ValidChain N L) (hlast : L.getLast hne = N) :
    (L.length - 1) * (gpf N + 1) < N := by
  set M := L.dropLast with hM_def
  have hsplit : M ++ [N] = L := by
    rw [hM_def, ← hlast]
    exact List.dropLast_append_getLast hne
  have hlenM : M.length = L.length - 1 := by
    have : M.length + 1 = L.length := by
      have h := congrArg List.length hsplit
      simp at h
      exact h
    omega
  by_cases hM_empty : M = []
  · rw [hM_empty] at hlenM
    simp at hlenM
    rw [← hlenM]
    omega
  · have hM_inc : M.Pairwise (· < ·) ∧ ∀ a ∈ M, a < N := by
      have hp := hL.2.1
      rw [← hsplit, List.pairwise_append] at hp
      exact ⟨hp.1, fun a ha => hp.2.2 a ha N (List.mem_singleton_self N)⟩
    have hM_dec : M.Pairwise (fun a b => gpf b < gpf a) ∧ ∀ a ∈ M, gpf N < gpf a := by
      have hp := hL.2.2
      rw [← hsplit, List.pairwise_append] at hp
      exact ⟨hp.1, fun a ha => hp.2.2 a ha N (List.mem_singleton_self N)⟩
    have hM_valid : ValidChain N M :=
      ⟨fun a ha => hL.1 a (hsplit ▸ List.mem_append_left [N] ha), hM_inc.1, hM_dec.1⟩
    set m := M.getLast hM_empty with hm_def
    have hm_mem : m ∈ M := List.getLast_mem hM_empty
    have hm_ge2 : 2 ≤ m := (hM_valid.1 m hm_mem).1
    have hm_lt_N : m < N := hM_inc.2 m hm_mem
    have hgpf_lt : gpf N + 1 ≤ gpf m := hM_dec.2 m hm_mem
    have hM_cof : M.length ≤ m / gpf m := validChain_last_cofactor_ge_length hM_empty hM_valid
    have hm_eq : m / gpf m * gpf m = m := Nat.div_mul_cancel (gpf_dvd_of_two_le hm_ge2)
    have hmul : M.length * (gpf N + 1) ≤ m / gpf m * gpf m :=
      Nat.mul_le_mul hM_cof hgpf_lt
    rw [← hlenM]
    omega

/-- Theorem 2 (Universal Record-Index Cofactor Bound):
    Every record index `N >= 2` of `gLe` (`gLe (N - 1) < gLe N`) satisfies
    `(gLe N - 1) * (gpf N + 1) < N`. -/
theorem erdos648_record_index_cofactor_bound {N : ℕ} (hN : 2 ≤ N)
    (hrec : gLe (N - 1) < gLe N) :
    (gLe N - 1) * (gpf N + 1) < N := by
  rcases exists_validChain_eq_gLe N with ⟨L, hL, hlen⟩
  have hne : L ≠ [] := by
    intro hemp
    subst hemp
    simp at hlen
    omega
  have hlast : L.getLast hne = N := by
    by_contra hne_N
    have hlast_le : L.getLast hne ≤ N - 1 := by
      have hle := (hL.1 (L.getLast hne) (List.getLast_mem hne)).2
      omega
    have hvalid_pred : ValidChain (N - 1) L := by
      refine ⟨fun a ha => ⟨(hL.1 a ha).1, le_trans (pairwise_last_ge hne hL.2.1 a ha) hlast_le⟩,
        hL.2.1, hL.2.2⟩
    have hle_pred : L.length ≤ gLe (N - 1) := length_le_gLe hvalid_pred
    omega
  rw [← hlen]
  exact erdos648_chain_ending_at_cofactor_bound hN hne hL hlast

/-- Helper concrete lower bounds for small N (pure arithmetic, no decide). -/
lemma gLe_ge_one {N : ℕ} (hN : 2 ≤ N) : 1 ≤ gLe N := by
  have hV : ValidChain N [2] :=
    ⟨fun a ha => by rw [List.mem_singleton] at ha; subst ha; exact ⟨le_rfl, hN⟩,
     List.pairwise_singleton _ _, List.pairwise_singleton _ _⟩
  exact length_le_gLe hV

lemma gpf_four : gpf 4 = 2 := by
  have h4 : (4 : ℕ) = 2 * 2 := rfl
  rw [h4, gpf_two_mul (by omega), gpf_prime Nat.prime_two]

lemma gpf_six : gpf 6 = 3 := by
  have h6 : (6 : ℕ) = 2 * 3 := rfl
  rw [h6, gpf_two_mul (by omega), gpf_prime Nat.prime_three]

lemma gpf_eight : gpf 8 = 2 := by
  have h8 : (8 : ℕ) = 2 * 4 := rfl
  rw [h8, gpf_two_mul (by omega), gpf_four]

lemma gLe_ge_two {N : ℕ} (hN : 4 ≤ N) : 2 ≤ gLe N := by
  have hV : ValidChain N [3, 4] := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> omega
    · simp
    · simp [gpf_prime Nat.prime_three, gpf_four]
  exact length_le_gLe hV

lemma gLe_ge_three {N : ℕ} (hN : 8 ≤ N) : 3 ≤ gLe N := by
  have hV : ValidChain N [5, 6, 8] := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> omega
    · simp
    · simp [gpf_prime Nat.prime_five, gpf_six, gpf_eight]
  exact length_le_gLe hV

/-- Theorem 3 (No Prime Record Index):
    For every prime `p >= 3`, `gLe p = gLe (p - 1)` (no prime >= 3 is in A391751). -/
theorem erdos648_no_prime_record {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    gLe p = gLe (p - 1) := by
  apply le_antisymm _ (gLe_mono (by omega))
  by_contra hnot
  have hrec : gLe (p - 1) < gLe p := by omega
  have h1 : 1 ≤ gLe (p - 1) := gLe_ge_one (by omega)
  have hbound := erdos648_record_index_cofactor_bound hp.two_le hrec
  rw [gpf_prime hp] at hbound
  have hge1 : 1 ≤ gLe p - 1 := by omega
  have hmul : 1 * (p + 1) ≤ (gLe p - 1) * (p + 1) := Nat.mul_le_mul_right (p + 1) hge1
  omega

/-- Theorem 4 (No Double-Prime Record Index):
    For every prime `p >= 3`, `gLe (2 * p) = gLe (2 * p - 1)`
    (no integer of the form `2 * p` with prime `p >= 3` is in A391751). -/
theorem erdos648_no_two_mul_prime_record {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    gLe (2 * p) = gLe (2 * p - 1) := by
  apply le_antisymm _ (gLe_mono (by omega))
  by_contra hnot
  have hrec : gLe (2 * p - 1) < gLe (2 * p) := by omega
  have h2 : 2 ≤ gLe (2 * p - 1) := gLe_ge_two (by omega)
  have hbound := erdos648_record_index_cofactor_bound (by omega) hrec
  rw [gpf_two_mul hp.two_le, gpf_prime hp] at hbound
  have hge2 : 2 ≤ gLe (2 * p) - 1 := by omega
  have hmul : 2 * (p + 1) ≤ (gLe (2 * p) - 1) * (p + 1) := Nat.mul_le_mul_right (p + 1) hge2
  omega

/-- Theorem 5 (No Triple-Prime Record Index):
    For every prime `p >= 2`, `gLe (3 * p) = gLe (3 * p - 1)`
    (no integer of the form `3 * p` with prime `p` is in A391751). -/
theorem erdos648_no_three_mul_prime_record {p : ℕ} (hp : p.Prime) :
    gLe (3 * p) = gLe (3 * p - 1) := by
  apply le_antisymm _ (gLe_mono (by omega))
  by_contra hnot
  have hrec : gLe (3 * p - 1) < gLe (3 * p) := by omega
  have hbound := erdos648_record_index_cofactor_bound (by have := hp.two_le; omega) hrec
  by_cases hp2 : p = 2
  · subst hp2
    have h2 : 2 ≤ gLe (3 * 2 - 1) := gLe_ge_two (by omega)
    have hg6 : gpf (3 * 2) = 3 := gpf_six
    rw [hg6] at hbound
    have hge2 : 2 ≤ gLe (3 * 2) - 1 := by omega
    have hmul : 2 * (3 + 1) ≤ (gLe (3 * 2) - 1) * (3 + 1) := Nat.mul_le_mul_right 4 hge2
    omega
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have h3 : 3 ≤ gLe (3 * p - 1) := gLe_ge_three (by omega)
    have hpgpf : p ≤ gpf (3 * p) :=
      le_gpf_of_prime_dvd hp ⟨3, Nat.mul_comm 3 p⟩ (by omega)
    have hge3 : 3 ≤ gLe (3 * p) - 1 := by omega
    have hmul : 3 * (p + 1) ≤ (gLe (3 * p) - 1) * (gpf (3 * p) + 1) :=
      Nat.mul_le_mul hge3 (by omega)
    omega

#print axioms erdos648_chain_ending_at_cofactor_bound
#print axioms erdos648_record_index_cofactor_bound
#print axioms erdos648_no_prime_record
#print axioms erdos648_no_two_mul_prime_record
#print axioms erdos648_no_three_mul_prime_record

end Erdos648CofactorBoundAndExcludedFamilies
