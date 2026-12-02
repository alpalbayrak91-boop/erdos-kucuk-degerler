import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.Divisors
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Erdős Problem 673 — Tao's Divisor-Ratio Bound (`Erdos673.erdos_673.variants.tao`)

Upstream target: `google-deepmind/formal-conjectures`
`FormalConjectures/ErdosProblems/673.lean`, theorem `Erdos673.erdos_673.variants.tao`.

## What this file proves
Proves universally for all `n m : ℕ` with `0 < n`, `1 < m`, and `m ∣ n` that
`((n / m).divisors.card : ℝ) / m ≤ G n ∧ G n ≤ n.divisors.card`,
where `G n = ∑ i : Fin (n.divisors.card - 1), (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1)`.
No `sorry`, no `native_decide`, no finite-point `decide` shortcuts.

## What this file does NOT prove
Does not prove `erdos_673.parts.i`, `erdos_673.parts.ii`, or `erdos_673.variants.average`
(which already have external Lean 4 formal proofs linked in upstream `673.lean`).
-/

namespace Erdos673

/-- If $1=d_1<\cdots <d_{\tau(n)}=n$ are the divisors of $n$ (here `Nat.nth (· ∣ n) i` is
$d_{i+1}$), then
$$G(n) = \sum_{1\leq i<\tau(n)}\frac{d_i}{d_{i+1}}.$$ -/
noncomputable def G (n : ℕ) : ℝ :=
  ∑ i : Fin (n.divisors.card - 1), (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1)

private lemma setOf_dvd_eq_divisors {n : ℕ} (hn : 0 < n) :
    {d : ℕ | d ∣ n} = (n.divisors : Set ℕ) := by
  ext d
  simp [Nat.mem_divisors, hn.ne']

private lemma finite_dvd {n : ℕ} (hn : 0 < n) : {d : ℕ | d ∣ n}.Finite := by
  rw [setOf_dvd_eq_divisors hn]
  exact n.divisors.finite_toSet

private lemma toFinset_card_dvd {n : ℕ} (hn : 0 < n) :
    (finite_dvd hn).toFinset.card = n.divisors.card := by
  have h : (finite_dvd hn).toFinset = n.divisors := by
    ext d
    simp [Set.Finite.mem_toFinset, Nat.mem_divisors, hn.ne']
  rw [h]

private lemma nth_dvd_strictMono {n : ℕ} (hn : 0 < n) {i j : ℕ}
    (hij : i < j) (hj : j < n.divisors.card) :
    Nat.nth (· ∣ n) i < Nat.nth (· ∣ n) j := by
  apply Nat.nth_strictMonoOn (finite_dvd hn)
  · show i < (finite_dvd hn).toFinset.card
    rw [toFinset_card_dvd hn]
    exact lt_trans hij hj
  · show j < (finite_dvd hn).toFinset.card
    rw [toFinset_card_dvd hn]
    exact hj
  · exact hij

private lemma nth_dvd_mem {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i < n.divisors.card) :
    Nat.nth (· ∣ n) i ∣ n := by
  have hi' : i < (finite_dvd hn).toFinset.card := by rwa [toFinset_card_dvd hn]
  exact Nat.nth_mem_of_lt_card (finite_dvd hn) hi'

private lemma nth_dvd_pos {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i < n.divisors.card) :
    0 < Nat.nth (· ∣ n) i := by
  exact Nat.pos_of_dvd_of_pos (nth_dvd_mem hn hi) hn

/-- Tao observed that, for any divisor $m\mid n$ with $m>1$,
$\frac{\tau(n/m)}{m} \leq G(n) \leq \tau(n)$. -/
theorem erdos_673.variants.tao (n m : ℕ) (hn : 0 < n) (hm : 1 < m) (hmn : m ∣ n) :
    ((n / m).divisors.card : ℝ) / m ≤ G n ∧ G n ≤ n.divisors.card := by
  constructor
  · let f : ℕ → ℕ := fun d => Nat.count (· ∣ n) d
    have hfin := finite_dvd hn
    have hcard_eq := toFinset_card_dvd hn
    have h_lt_sub : ∀ d ∈ (n / m).divisors, f d < n.divisors.card - 1 := by
      intro d hd
      have hd_dvd_nm : d ∣ n / m := (Nat.mem_divisors.mp hd).1
      have hnm_pos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hmn) (by omega)
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_nm hnm_pos
      have hd_dvd : d ∣ n := dvd_trans hd_dvd_nm (Nat.div_dvd_of_dvd hmn)
      have hmd_dvd : m * d ∣ n := by
        rcases hd_dvd_nm with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        calc n = m * (n / m) := (Nat.mul_div_cancel' hmn).symm
          _ = m * (d * k) := by rw [hk]
          _ = (m * d) * k := by ring
      have hd_lt_md : d < m * d := lt_mul_of_one_lt_left hd_pos hm
      have hcount_d_lt_md : f d < f (m * d) := Nat.count_strict_mono hd_dvd hd_lt_md
      have hcount_md_lt : f (m * d) < n.divisors.card := by
        rw [← hcard_eq]
        exact Nat.count_lt_card hfin hmd_dvd
      omega
    let g : ℕ → Fin (n.divisors.card - 1) := fun d =>
      if h : f d < n.divisors.card - 1 then ⟨f d, h⟩ else ⟨0, by
        have hnm_pos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hmn) (by omega)
        have h1 : 1 ∈ (n / m).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hnm_pos.ne'⟩
        have h1lt := h_lt_sub 1 h1
        omega⟩
    have hg_inj : Set.InjOn g ((n / m).divisors : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      have h1 := h_lt_sub d₁ hd₁
      have h2 := h_lt_sub d₂ hd₂
      have heq' : f d₁ = f d₂ := by
        have hval := congrArg Fin.val heq
        simpa [g, h1, h2] using hval
      have hd₁_dvd : d₁ ∣ n := dvd_trans (Nat.mem_divisors.mp hd₁).1 (Nat.div_dvd_of_dvd hmn)
      have hd₂_dvd : d₂ ∣ n := dvd_trans (Nat.mem_divisors.mp hd₂).1 (Nat.div_dvd_of_dvd hmn)
      have e1 : Nat.nth (· ∣ n) (f d₁) = d₁ := Nat.nth_count (p := (· ∣ n)) hd₁_dvd
      have e2 : Nat.nth (· ∣ n) (f d₂) = d₂ := Nat.nth_count (p := (· ∣ n)) hd₂_dvd
      rw [← e1, ← e2, heq']
    have hterm_nonneg : ∀ i : Fin (n.divisors.card - 1),
        0 ≤ (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1) := by
      intro i
      positivity
    have hsum_le : ∑ d ∈ (n / m).divisors, (1 : ℝ) / m ≤ G n := by
      rw [G]
      calc ∑ d ∈ (n / m).divisors, (1 : ℝ) / m
          ≤ ∑ d ∈ (n / m).divisors, ((Nat.nth (· ∣ n) (g d) : ℝ) / Nat.nth (· ∣ n) ((g d : ℕ) + 1)) := by
            apply Finset.sum_le_sum
            intro d hd
            have hlt := h_lt_sub d hd
            have hgd : (g d : ℕ) = f d := by simp [g, hlt]
            rw [hgd]
            have hd_dvd_nm : d ∣ n / m := (Nat.mem_divisors.mp hd).1
            have hnm_pos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hmn) (by omega)
            have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_nm hnm_pos
            have hd_dvd : d ∣ n := dvd_trans hd_dvd_nm (Nat.div_dvd_of_dvd hmn)
            have hmd_dvd : m * d ∣ n := by
              rcases hd_dvd_nm with ⟨k, hk⟩
              refine ⟨k, ?_⟩
              calc n = m * (n / m) := (Nat.mul_div_cancel' hmn).symm
                _ = m * (d * k) := by rw [hk]
                _ = (m * d) * k := by ring
            have hnth_d : Nat.nth (· ∣ n) (f d) = d := Nat.nth_count (p := (· ∣ n)) hd_dvd
            have hnext_le : Nat.nth (· ∣ n) (f d + 1) ≤ m * d := by
              have hfd1_le : f d + 1 ≤ f (m * d) := Nat.count_strict_mono hd_dvd (lt_mul_of_one_lt_left hd_pos hm)
              have hcount_md_lt : f (m * d) < n.divisors.card := by
                rw [← hcard_eq]
                exact Nat.count_lt_card hfin hmd_dvd
              have hmono : Nat.nth (· ∣ n) (f d + 1) ≤ Nat.nth (· ∣ n) (f (m * d)) := by
                rcases eq_or_lt_of_le hfd1_le with heq | hlt'
                · rw [heq]
                · exact le_of_lt (nth_dvd_strictMono hn hlt' hcount_md_lt)
              have hnth_md : Nat.nth (· ∣ n) (f (m * d)) = m * d := Nat.nth_count (p := (· ∣ n)) hmd_dvd
              rwa [hnth_md] at hmono
            have hnext_pos : (0 : ℝ) < Nat.nth (· ∣ n) (f d + 1) := by
              exact_mod_cast nth_dvd_pos hn (by omega)
            have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
            rw [hnth_d, div_le_div_iff₀ hm_pos hnext_pos, one_mul]
            have hnext_le_r : (Nat.nth (· ∣ n) (f d + 1) : ℝ) ≤ (m : ℝ) * (d : ℝ) := by
              exact_mod_cast hnext_le
            linarith
        _ = ∑ i ∈ (n / m).divisors.image g, ((Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1)) := by
            rw [Finset.sum_image hg_inj]
        _ ≤ ∑ i : Fin (n.divisors.card - 1), ((Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1)) := by
            exact Finset.sum_le_univ_sum_of_nonneg hterm_nonneg
    simpa [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using hsum_le
  · rw [G]
    calc ∑ i : Fin (n.divisors.card - 1), (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1)
        ≤ ∑ _i : Fin (n.divisors.card - 1), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have hlt : Nat.nth (· ∣ n) i < Nat.nth (· ∣ n) (i + 1) := by
            exact nth_dvd_strictMono hn (Nat.lt_succ_self i) (by omega)
          have hpos : (0 : ℝ) < Nat.nth (· ∣ n) (i + 1) := by
            exact_mod_cast nth_dvd_pos hn (by omega)
          rw [div_le_one hpos]
          exact_mod_cast le_of_lt hlt
      _ = (n.divisors.card - 1 : ℕ) := by simp
      _ ≤ (n.divisors.card : ℝ) := by exact_mod_cast Nat.sub_le _ _

end Erdos673
