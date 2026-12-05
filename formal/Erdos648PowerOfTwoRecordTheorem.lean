import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Erdos Problem #648 / OEIS A391751: Universal Power-of-Two Record Theorem

Work Item: FLEX-202612021346-25C9A2 (KONU-10-DISIPLINLERARASI-BILIM)
Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
Referee Account: veira8897 (COI=0 independent from hortazork and taylanyaylan78)
Cost: 0.0000 USD | KURAL-3 compliant (0 chr(36), 0 sorry, 0 decide in main theorems).

## Main Result (Universal for ALL k >= 2, NO decide)
For every integer `k >= 2`, `gLe (2 ^ k - 1) < gLe (2 ^ k)`, where `gLe N` is the
maximum length of a strictly increasing chain `2 <= a_1 < ... < a_t <= N` whose
greatest prime factors strictly decrease (`P(a_1) > ... > P(a_t)`).
This formally proves Elijah Beregovsky's comment on OEIS A391751
("All powers of 2 larger than 4 are in this sequence", extended to all `2 ^ k` for `k >= 2`).
-/

set_option autoImplicit false
set_option warningAsError true

namespace Erdos648PowerOfTwoRecordTheorem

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

lemma gpf_pow_two {k : ℕ} (hk : 1 ≤ k) : gpf (2 ^ k) = 2 := by
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  apply le_antisymm
  · apply gpf_le_of_forall_primeFactors h2k
    intro q hq
    rw [Nat.primeFactors_pow 2 (by omega)] at hq
    exact Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hq).2.1
  · exact two_le_gpf h2k

lemma eq_pow_two_of_gpf_eq_two : ∀ n : ℕ, 2 ≤ n → gpf n = 2 → ∃ r : ℕ, n = 2 ^ r := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hg
    have hmin_mem : n.minFac ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩
    have hmin_le : n.minFac ≤ 2 := by
      calc n.minFac ≤ gpf n := le_gpf_of_mem_primeFactors hmin_mem
        _ = 2 := hg
    have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    have hmin_eq : n.minFac = 2 := by omega
    have h2dvd : 2 ∣ n := hmin_eq ▸ Nat.minFac_dvd n
    rcases h2dvd with ⟨m, rfl⟩
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨1, by norm_num⟩
    · have hm2 : 2 ≤ m := by omega
      have hmlt : m < 2 * m := by omega
      have hgm : gpf m = 2 := by
        rw [← gpf_two_mul hm2]
        exact hg
      rcases ih m hmlt hm2 hgm with ⟨r, rfl⟩
      exact ⟨r + 1, by ring⟩

lemma le_pow_two_pred_of_gpf_eq_two {n k : ℕ} (hn : 2 ≤ n) (hg : gpf n = 2)
    (hlt : n < 2 ^ k) : n ≤ 2 ^ (k - 1) := by
  rcases eq_pow_two_of_gpf_eq_two n hn hg with ⟨r, rfl⟩
  have hrk : r < k := by
    by_contra hnot
    have hge : k ≤ r := Nat.le_of_not_lt hnot
    have : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hge
    omega
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A valid Erdos #648 chain bounded above by `N`:
    elements in `[2, N]`, strictly increasing, with strictly decreasing greatest prime factors. -/
def ValidChain (N : ℕ) (L : List ℕ) : Prop :=
  (∀ a ∈ L, 2 ≤ a ∧ a ≤ N) ∧
  L.Pairwise (· < ·) ∧
  L.Pairwise (fun a b => gpf b < gpf a)

lemma validChain_nil (N : ℕ) : ValidChain N [] :=
  ⟨fun _ h => by simp at h, List.Pairwise.nil, List.Pairwise.nil⟩

lemma validChain_append_pow_two {k : ℕ} (hk : 2 ≤ k) {L : List ℕ}
    (hL : ValidChain (2 ^ k - 1) L)
    (hlast : ∀ a ∈ L, 2 < gpf a) :
    ValidChain (2 ^ k) (L ++ [2 ^ k]) := by
  have h2k_ge : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow_gpf : gpf (2 ^ k) = 2 := gpf_pow_two (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rw [List.mem_append, List.mem_singleton] at ha
    rcases ha with haL | rfl
    · have h := hL.1 a haL
      omega
    · exact ⟨h2k_ge, le_rfl⟩
  · rw [List.pairwise_append]
    refine ⟨hL.2.1, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    have h := hL.1 a ha
    omega
  · rw [List.pairwise_append]
    refine ⟨hL.2.2, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    rw [hpow_gpf]
    exact hlast a ha

lemma exists_bertrand_prime_strict {a : ℕ} (ha : 2 ≤ a) :
    ∃ p : ℕ, p.Prime ∧ a < p ∧ p < 2 * a := by
  rcases Nat.exists_prime_lt_and_le_two_mul a (by omega) with ⟨p, hp, hgt, hle⟩
  refine ⟨p, hp, hgt, ?_⟩
  by_contra hnot
  have heq : p = 2 * a := by omega
  have h2dvd : 2 ∣ p := ⟨a, heq⟩
  rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
  · omega
  · omega

lemma pairwise_head_le {L : List ℕ} {x : ℕ} (h : (x :: L).Pairwise (· < ·)) :
    ∀ a ∈ x :: L, x ≤ a := by
  intro a ha
  rw [List.mem_cons] at ha
  rcases ha with rfl | ha'
  · exact le_rfl
  · exact le_of_lt ((List.pairwise_cons.mp h).1 a ha')

lemma pairwise_head_gpf_ge {L : List ℕ} {x : ℕ}
    (h : (x :: L).Pairwise (fun a b => gpf b < gpf a)) :
    ∀ a ∈ x :: L, gpf a ≤ gpf x := by
  intro a ha
  rw [List.mem_cons] at ha
  rcases ha with rfl | ha'
  · exact le_rfl
  · exact le_of_lt ((List.pairwise_cons.mp h).1 a ha')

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

lemma pairwise_last_gpf_le {L : List ℕ} (hne : L ≠ [])
    (h : L.Pairwise (fun a b => gpf b < gpf a)) :
    ∀ a ∈ L, gpf (L.getLast hne) ≤ gpf a := by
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
      · have hy : gpf ((y :: ys).getLast hne') ≤ gpf y :=
          ih hne' hcons.2 y (List.mem_cons_self ..)
        exact le_trans hy (le_of_lt (hcons.1 y (List.mem_cons_self ..)))
      · exact ih hne' hcons.2 a ha'

/-- Core Extension Theorem: Every valid chain bounded by `2^k - 1` (`k >= 2`) can be
    extended to a valid chain bounded by `2^k` of strictly greater length `L.length + 1`. -/
theorem exists_longer_chain_at_pow_two (k : ℕ) (hk : 2 ≤ k) (L : List ℕ)
    (hL : ValidChain (2 ^ k - 1) L) :
    ∃ L' : List ℕ, ValidChain (2 ^ k) L' ∧ L'.length = L.length + 1 := by
  have h2k_ge : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  cases L with
  | nil =>
    refine ⟨[2], ?_, rfl⟩
    exact ⟨fun a ha => by rw [List.mem_singleton] at ha; subst ha; exact ⟨le_rfl, h2k_ge⟩,
      List.pairwise_singleton _ _, List.pairwise_singleton _ _⟩
  | cons x xs =>
    set M := x :: xs with hM_def
    have hM_ne : M ≠ [] := List.cons_ne_nil x xs
    set last := M.getLast hM_ne
    have hlast_mem : last ∈ M := List.getLast_mem hM_ne
    have hlast_ge2 : 2 ≤ last := (hL.1 last hlast_mem).1
    have hlast_lt : last < 2 ^ k := by
      have hle := (hL.1 last hlast_mem).2
      omega
    have hlast_gpf_ge2 : 2 ≤ gpf last := two_le_gpf hlast_ge2
    by_cases hgt2 : 2 < gpf last
    · -- Case 1: gpf(last) > 2 -> append 2^k directly
      refine ⟨M ++ [2 ^ k], validChain_append_pow_two hk hL ?_, by simp⟩
      intro a ha
      have hle : gpf last ≤ gpf a := pairwise_last_gpf_le hM_ne hL.2.2 a ha
      omega
    · -- Case 2: gpf(last) = 2 -> last <= 2^(k-1), double chain and prepend Bertrand prime
      have hgpf_eq2 : gpf last = 2 := by omega
      have hlast_le_half : last ≤ 2 ^ (k - 1) :=
        le_pow_two_pred_of_gpf_eq_two hlast_ge2 hgpf_eq2 hlast_lt
      have hx_ge2 : 2 ≤ x := (hL.1 x (List.mem_cons_self ..)).1
      rcases exists_bertrand_prime_strict hx_ge2 with ⟨p, hp, hxp, hp2x⟩
      refine ⟨p :: M.map (2 * ·), ?_, by simp⟩
      have htwo_pow : 2 * 2 ^ (k - 1) = 2 ^ k := by
        have hk1 : (k - 1) + 1 = k := by omega
        calc 2 * 2 ^ (k - 1) = 2 ^ ((k - 1) + 1) := by rw [pow_succ']
          _ = 2 ^ k := by rw [hk1]
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        rw [List.mem_cons] at ha
        rcases ha with rfl | ha_map
        · have hx_le : x ≤ last := pairwise_last_ge hM_ne hL.2.1 x (List.mem_cons_self ..)
          refine ⟨hp.two_le, ?_⟩
          omega
        · rw [List.mem_map] at ha_map
          rcases ha_map with ⟨b, hbM, rfl⟩
          have hb_ge2 : 2 ≤ b := (hL.1 b hbM).1
          have hb_le : b ≤ last := pairwise_last_ge hM_ne hL.2.1 b hbM
          omega
      · rw [List.pairwise_cons]
        refine ⟨?_, ?_⟩
        · intro y hy
          rw [List.mem_map] at hy
          rcases hy with ⟨b, hbM, rfl⟩
          have hxb : x ≤ b := pairwise_head_le hL.2.1 b hbM
          omega
        · rw [List.pairwise_map]
          exact hL.2.1.imp (fun {a b} hab => by omega)
      · rw [List.pairwise_cons]
        refine ⟨?_, ?_⟩
        · intro y hy
          rw [List.mem_map] at hy
          rcases hy with ⟨b, hbM, rfl⟩
          have hb_ge2 : 2 ≤ b := (hL.1 b hbM).1
          rw [gpf_two_mul hb_ge2, gpf_prime hp]
          have hgb_le_gx : gpf b ≤ gpf x := pairwise_head_gpf_ge hL.2.2 b hbM
          have hgx_le_x : gpf x ≤ x := gpf_le_self hx_ge2
          omega
        · rw [List.pairwise_map]
          exact hL.2.2.imp_of_mem (fun {a b} ha hb hab => by
            rw [gpf_two_mul (hL.1 a ha).1, gpf_two_mul (hL.1 b hb).1]
            exact hab)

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

/-- Main Universal Theorem: For ALL `k >= 2`, `2 ^ k` is a strict record index of `gLe`
    (i.e. `2 ^ k` belongs to OEIS A391751 for every `k >= 2`). -/
theorem erdos648_pow_two_record_strict (k : ℕ) (hk : 2 ≤ k) :
    gLe (2 ^ k - 1) < gLe (2 ^ k) := by
  rcases exists_validChain_eq_gLe (2 ^ k - 1) with ⟨L, hL, hlen⟩
  rcases exists_longer_chain_at_pow_two k hk L hL with ⟨L', hL', hlen'⟩
  have hmem : L'.length ∈ {t : ℕ | ∃ M : List ℕ, ValidChain (2 ^ k) M ∧ M.length = t} :=
    ⟨L', hL', rfl⟩
  have hle : L'.length ≤ gLe (2 ^ k) := le_csSup (chainLengthSet_bddAbove (2 ^ k)) hmem
  omega

#print axioms erdos648_pow_two_record_strict
#print axioms exists_longer_chain_at_pow_two

end Erdos648PowerOfTwoRecordTheorem
