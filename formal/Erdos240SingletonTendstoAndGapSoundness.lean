import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith

open Filter

namespace Erdos675

def composedOf (P : Set ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ P}

end Erdos675

namespace Erdos240

noncomputable def a (P : Set ℕ) (i : ℕ) : ℕ :=
  Nat.nth (· ∈ Erdos675.composedOf P) i

theorem pow_mem_composedOf_singleton {p : ℕ} (hp : p.Prime) (k : ℕ) :
    p ^ k ∈ Erdos675.composedOf {p} := by
  refine ⟨pow_pos hp.pos k, fun q hq hqd => ?_⟩
  rw [Set.mem_singleton_iff]
  exact (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hqd) |>.resolve_left hq.ne_one

theorem mem_composedOf_singleton_iff {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m ∈ Erdos675.composedOf {p} ↔ ∃ k : ℕ, p ^ k = m := by
  constructor
  · intro hm
    rcases hm with ⟨hm_pos, hfac⟩
    induction m using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_ne n 1 with rfl | hn1
      · exact ⟨0, pow_zero p⟩
      · obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hn1
        have hqp : q = p := Set.mem_singleton_iff.mp (hfac q hq_prime hq_dvd)
        subst hqp
        rcases hq_dvd with ⟨n', rfl⟩
        have hn'_pos : 0 < n' := Nat.pos_of_mul_pos_left hm_pos
        have hn'_lt : n' < q * n' := lt_mul_of_one_lt_left hn'_pos hq_prime.one_lt
        have hn'_fac : ∀ r : ℕ, r.Prime → r ∣ n' → r ∈ ({q} : Set ℕ) := fun r hr hrd =>
          hfac r hr (dvd_mul_of_dvd_right hrd q)
        obtain ⟨k, rfl⟩ := ih n' hn'_lt hn'_pos hn'_fac
        exact ⟨k + 1, by rw [pow_succ']⟩
  · rintro ⟨k, rfl⟩
    exact pow_mem_composedOf_singleton hp k

theorem composedOf_singleton_eq_range {p : ℕ} (hp : p.Prime) :
    Erdos675.composedOf {p} = Set.range (fun k : ℕ => p ^ k) := by
  ext m
  simp [mem_composedOf_singleton_iff hp]

theorem pow_strictMono_right {p : ℕ} (hp : p.Prime) : StrictMono (fun k : ℕ => p ^ k) :=
  strictMono_nat_of_lt_succ fun k => by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos hp.pos k) hp.one_lt

theorem composedOf_singleton_infinite {p : ℕ} (hp : p.Prime) :
    (Erdos675.composedOf {p}).Infinite := by
  rw [composedOf_singleton_eq_range hp]
  exact Set.infinite_range_of_injective (pow_strictMono_right hp).injective

theorem a_singleton_eq_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    a {p} i = p ^ i := by
  unfold a
  have hstrict : StrictMono (fun k : ℕ => p ^ k) := pow_strictMono_right hp
  have hinf : (Set.ofPred (· ∈ Erdos675.composedOf {p})).Infinite := composedOf_singleton_infinite hp
  have hcomp := Nat.nth_comp_of_strictMono (p := (· ∈ Erdos675.composedOf {p})) (n := i) hstrict
    (fun k hk => (mem_composedOf_singleton_iff hp k).mp hk)
    (fun hfi => absurd hfi hinf)
  have htrue : (fun j : ℕ => p ^ j ∈ Erdos675.composedOf {p}) = (fun _ : ℕ => True) := by
    ext j; simp [pow_mem_composedOf_singleton hp j]
  rw [htrue, Nat.nth_true] at hcomp
  exact hcomp.symm

theorem a_singleton_gap_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    a {p} (i + 1) - a {p} i = p ^ i * (p - 1) := by
  rw [a_singleton_eq_pow hp (i + 1), a_singleton_eq_pow hp i, pow_succ, ← Nat.mul_sub_one]

theorem a_singleton_gap_ge_id {p : ℕ} (hp : p.Prime) (i : ℕ) :
    i ≤ a {p} (i + 1) - a {p} i := by
  rw [a_singleton_gap_eq hp i]
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have h1 : i < p ^ i := Nat.lt_pow_self hp.one_lt
  have h2 : p ^ i ≤ p ^ i * (p - 1) := Nat.le_mul_of_pos_right _ hp1
  omega

theorem erdos_240_singleton_tendsto {p : ℕ} (hp : p.Prime) :
    Tendsto (fun i ↦ a {p} (i + 1) - a {p} i) atTop atTop :=
  tendsto_atTop_mono (a_singleton_gap_ge_id hp) tendsto_id

end Erdos240
