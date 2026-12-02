-- AlpLab Bulut v15 | KONU-10-DISIPLINLERARASI-BILIM / KONU-3-LEAN4-META-DENETIM
-- Paket: IS-AHORTAZ-55E6FD | Hesap: hortazork | Maliyet: 0.0000 USD
-- Upstream PR dogrulama koprusu: google-deepmind/formal-conjectures
-- FormalConjectures/Wikipedia/SparseRuler.lean (SHA e5f9d35a5b75ac2d3012569d9c6b6cc918a9fdc8)
-- ve FormalConjecturesForMathlib/Combinatorics/Additive/DifferenceBasis.lean ile birebir imza.

import Mathlib.Algebra.Group.Pointwise.Finset.Basic

set_option autoImplicit false
set_option warningAsError true

open scoped Pointwise

namespace Finset
variable {G : Type*} [DecidableEq G] [Sub G]

def IsDifferenceBasis (A S : Finset G) : Prop := S ⊆ A - A

theorem isDifferenceBasis_iff {A S : Finset G} :
    IsDifferenceBasis A S ↔ ∀ x ∈ S, ∃ a ∈ A, ∃ b ∈ A, a - b = x := by
  simp only [IsDifferenceBasis, subset_iff, mem_sub]

end Finset

namespace SparseRuler

/-- A ruler is described by its list of segment lengths (gaps) `g`, so that its marks are
the partial sums `0 = m_0 < m_1 < ... < m_n = L`. -/
def marks (g : List ℕ) : Finset ℕ :=
  (Finset.range (g.length + 1)).image (fun i => (g.take i).sum)

/-- A ruler is complete if its marks form a difference basis for `{0, 1, ..., L}`. -/
def IsComplete (g : List ℕ) : Prop :=
  (marks g).IsDifferenceBasis (Finset.range (g.sum + 1))

/-- A complete ruler is minimal if no complete ruler of the same length has fewer segments. -/
def IsMinimal (g : List ℕ) : Prop :=
  IsComplete g ∧ ∀ g' : List ℕ, IsComplete g' → g'.sum = g.sum → g.length ≤ g'.length

/-- A complete ruler is maximal if no complete ruler with the same number of segments has greater length. -/
def IsMaximal (g : List ℕ) : Prop :=
  IsComplete g ∧ ∀ g' : List ℕ, IsComplete g' → g'.length = g.length → g'.sum ≤ g.sum

/-- A ruler is optimal if it is both minimal and maximal. -/
def IsOptimal (g : List ℕ) : Prop := IsMinimal g ∧ IsMaximal g

/-- The Wichmann ruler `W(r, s)` given by its segment-length sequence (exact upstream definition). -/
def wichmannGaps (r s : ℕ) : List ℕ :=
  List.replicate r 1 ++ [r + 1] ++ List.replicate r (2 * r + 1) ++
    List.replicate s (4 * r + 3) ++ List.replicate (r + 1) (2 * r + 2) ++ List.replicate r 1

private theorem sum_replicate_nat (n x : ℕ) : (List.replicate n x).sum = n * x := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.sum_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

private theorem add_sub_mul_of_le (n m x : ℕ) (h : m ≤ n) :
    (n - m) * x + m * x = n * x := by
  rw [← Nat.add_mul]
  have hn : n - m + m = n := by omega
  rw [hn]

private theorem take_le_left (l1 l2 : List ℕ) (i : ℕ) (h : i ≤ l1.length) :
    (l1 ++ l2).take i = l1.take i := by
  rw [List.take_append]
  have h0 : i - l1.length = 0 := by omega
  rw [h0]
  simp

private theorem take_ge_self (l : List ℕ) (i : ℕ) (h : l.length ≤ i) : l.take i = l := by
  induction l generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp at h
    | succ j =>
      simp only [List.length_cons] at h
      simp [ih j (by omega)]

private theorem take_append_exact (l1 l2 : List ℕ) (k : ℕ) :
    (l1 ++ l2).take (l1.length + k) = l1 ++ l2.take k := by
  rw [List.take_append, take_ge_self l1 (l1.length + k) (by omega)]
  have hk : l1.length + k - l1.length = k := by omega
  rw [hk]

private theorem take_append_of_len (l1 l2 : List ℕ) (n k : ℕ) (h : l1.length = n) :
    (l1 ++ l2).take (n + k) = l1 ++ l2.take k := by
  subst h
  exact take_append_exact l1 l2 k

private theorem take_replicate_le (n k x : ℕ) (h : k ≤ n) :
    (List.replicate n x).take k = List.replicate k x := by
  rw [List.take_replicate]
  have hm : min k n = k := by omega
  rw [hm]

private theorem sum_reverse_nat (g : List ℕ) : g.reverse.sum = g.sum := by
  induction g with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, List.sum_append, List.sum_cons, List.sum_nil, ih]
    omega

private theorem take_sum_le_sum (g : List ℕ) (i : ℕ) : (g.take i).sum ≤ g.sum := by
  have h := congrArg List.sum (List.take_append_drop i g)
  rw [List.sum_append] at h
  omega

private theorem reverse_take_sum (g : List ℕ) (i : ℕ) :
    (g.reverse.take (g.length - i)).sum = g.sum - (g.take i).sum := by
  have hsplit : g.reverse = (g.drop i).reverse ++ (g.take i).reverse := by
    conv => lhs; rw [← List.take_append_drop i g]
    rw [List.reverse_append]
  have hlen : (g.drop i).reverse.length = g.length - i := by
    simp [List.length_reverse, List.length_drop]
  rw [hsplit, take_le_left _ _ _ (by omega), take_ge_self _ _ (by omega), sum_reverse_nat]
  have hsum := congrArg List.sum (List.take_append_drop i g)
  rw [List.sum_append] at hsum
  omega

private theorem b3_eq_period_mul (r s : ℕ) :
    (r + 1) * (2 * r + 1) + s * (4 * r + 3) + (r + 1) * (2 * r + 2) =
      (r + s + 1) * (4 * r + 3) := by
  have hpair : (r + 1) * (2 * r + 1) + (r + 1) * (2 * r + 2) = (r + 1) * (4 * r + 3) := by
    rw [← Nat.mul_add]
    have h43 : (2 * r + 1) + (2 * r + 2) = 4 * r + 3 := by omega
    rw [h43]
  have hrhs : (r + s + 1) * (4 * r + 3) = (r + 1) * (4 * r + 3) + s * (4 * r + 3) := by
    have hrs : r + s + 1 = (r + 1) + s := by omega
    rw [hrs, Nat.add_mul]
  omega

private def wichmannGapsR (r s : ℕ) : List ℕ :=
  List.replicate r 1 ++ ([r + 1] ++ (List.replicate r (2 * r + 1) ++
    (List.replicate s (4 * r + 3) ++ (List.replicate (r + 1) (2 * r + 2) ++ List.replicate r 1))))

private theorem wichmannGaps_eq_R (r s : ℕ) : wichmannGaps r s = wichmannGapsR r s := by
  simp [wichmannGaps, wichmannGapsR, List.append_assoc]

/-- The Wichmann ruler `W(r, s)` has `4r + s + 2` segments. -/
lemma wichmannGaps_length (r s : ℕ) : (wichmannGaps r s).length = 4 * r + s + 2 := by
  simp only [wichmannGaps, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

private theorem wichmannGapsR_length (r s : ℕ) : (wichmannGapsR r s).length = 4 * r + s + 2 := by
  rw [← wichmannGaps_eq_R, wichmannGaps_length]

private theorem wichmannGapsR_sum_period_form (r s : ℕ) :
    (wichmannGapsR r s).sum = (r + s + 1) * (4 * r + 3) + r := by
  simp only [wichmannGapsR, List.sum_append, sum_replicate_nat, List.sum_cons, List.sum_nil]
  have hb1 : r * 1 + (r + 1 + 0) + r * (2 * r + 1) = (r + 1) * (2 * r + 1) := by
    have h1 : (r + 1) * (2 * r + 1) = r * (2 * r + 1) + 1 * (2 * r + 1) := by
      rw [Nat.add_mul]
    omega
  have hb3 := b3_eq_period_mul r s
  omega

/-- The Wichmann ruler `W(r, s)` has length `4r(r + s + 2) + 3(s + 1)`. -/
lemma wichmannGaps_sum (r s : ℕ) :
    (wichmannGaps r s).sum = 4 * r * (r + s + 2) + 3 * (s + 1) := by
  rw [wichmannGaps_eq_R, wichmannGapsR_sum_period_form]
  have h1 : (r + s + 1) * (4 * r + 3) = (r + s + 1) * (4 * r) + (r + s + 1) * 3 := by
    rw [Nat.mul_add]
  have h2 : (r + s + 1) * (4 * r) = 4 * r * (r + s + 1) := by
    rw [Nat.mul_comm]
  have h3 : 4 * r * (r + s + 2) = 4 * r * (r + s + 1) + 4 * r * 1 := by
    have hs : r + s + 2 = (r + s + 1) + 1 := by omega
    rw [hs, Nat.mul_add]
  omega

theorem mem_marks_iff (g : List ℕ) (x : ℕ) :
    x ∈ marks g ↔ ∃ i : ℕ, i ≤ g.length ∧ (g.take i).sum = x := by
  simp only [marks, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩

theorem isComplete_iff_exists_marks (g : List ℕ) :
    IsComplete g ↔
      ∀ k : ℕ, k ≤ g.sum →
        ∃ a b : ℕ, (∃ i ≤ g.length, (g.take i).sum = a) ∧
          (∃ j ≤ g.length, (g.take j).sum = b) ∧ a - b = k := by
  simp only [IsComplete, Finset.isDifferenceBasis_iff, Finset.mem_range, mem_marks_iff]
  constructor
  · intro h k hk
    rcases h k (by omega) with ⟨a, ha, b, hb, hab⟩
    exact ⟨a, b, ha, hb, hab⟩
  · intro h k hk
    rcases h k (by omega) with ⟨a, b, ha, hb, hab⟩
    exact ⟨a, ha, b, hb, hab⟩

private def IsMark (g : List ℕ) (x : ℕ) : Prop :=
  ∃ i : ℕ, i ≤ g.length ∧ (g.take i).sum = x

private theorem mem_marks_A (r s a : ℕ) (ha : a ≤ r) :
    IsMark (wichmannGapsR r s) a := by
  refine ⟨a, ?_, ?_⟩
  · rw [wichmannGapsR_length]; omega
  · unfold wichmannGapsR
    rw [take_le_left (List.replicate r 1) _ a (by simp [ha])]
    rw [take_replicate_le r a 1 ha, sum_replicate_nat]
    omega

private theorem mem_marks_C (r s c : ℕ) (hc : c ≤ r + 1) :
    IsMark (wichmannGapsR r s) (c * (2 * r + 1)) := by
  cases c with
  | zero =>
    simpa using mem_marks_A r s 0 (by omega)
  | succ k =>
    have hk : k ≤ r := by omega
    refine ⟨r + (1 + k), ?_, ?_⟩
    · rw [wichmannGapsR_length]; omega
    · unfold wichmannGapsR
      rw [take_append_of_len _ _ r (1 + k) (by simp)]
      rw [take_append_of_len _ _ 1 k rfl]
      rw [take_le_left (List.replicate r (2 * r + 1)) _ k (by simp [hk])]
      rw [take_replicate_le r k (2 * r + 1) hk]
      simp only [List.sum_append, sum_replicate_nat, List.sum_cons, List.sum_nil]
      have hmul : (k + 1) * (2 * r + 1) = k * (2 * r + 1) + 1 * (2 * r + 1) := by
        rw [Nat.add_mul]
      omega

private theorem mem_marks_D (r s u : ℕ) (hu : u ≤ s) :
    IsMark (wichmannGapsR r s) ((r + 1) * (2 * r + 1) + u * (4 * r + 3)) := by
  refine ⟨r + (1 + (r + u)), ?_, ?_⟩
  · rw [wichmannGapsR_length]; omega
  · unfold wichmannGapsR
    rw [take_append_of_len _ _ r (1 + (r + u)) (by simp)]
    rw [take_append_of_len _ _ 1 (r + u) rfl]
    rw [take_append_of_len _ _ r u (by simp)]
    rw [take_le_left (List.replicate s (4 * r + 3)) _ u (by simp [hu])]
    rw [take_replicate_le s u (4 * r + 3) hu]
    simp only [List.sum_append, sum_replicate_nat, List.sum_cons, List.sum_nil]
    have hmul : (r + 1) * (2 * r + 1) = r * (2 * r + 1) + 1 * (2 * r + 1) := by
      rw [Nat.add_mul]
    omega

private theorem mem_marks_E (r s v : ℕ) (hv : v ≤ r + 1) :
    IsMark (wichmannGapsR r s)
      ((r + 1) * (2 * r + 1) + s * (4 * r + 3) + v * (2 * r + 2)) := by
  refine ⟨r + (1 + (r + (s + v))), ?_, ?_⟩
  · rw [wichmannGapsR_length]; omega
  · unfold wichmannGapsR
    rw [take_append_of_len _ _ r (1 + (r + (s + v))) (by simp)]
    rw [take_append_of_len _ _ 1 (r + (s + v)) rfl]
    rw [take_append_of_len _ _ r (s + v) (by simp)]
    rw [take_append_of_len _ _ s v (by simp)]
    rw [take_le_left (List.replicate (r + 1) (2 * r + 2)) _ v (by simp [hv])]
    rw [take_replicate_le (r + 1) v (2 * r + 2) hv]
    simp only [List.sum_append, sum_replicate_nat, List.sum_cons, List.sum_nil]
    have hmul : (r + 1) * (2 * r + 1) = r * (2 * r + 1) + 1 * (2 * r + 1) := by
      rw [Nat.add_mul]
    omega

private theorem mem_marks_F (r s w : ℕ) (hw : w ≤ r) :
    IsMark (wichmannGapsR r s) ((r + s + 1) * (4 * r + 3) + w) := by
  refine ⟨r + (1 + (r + (s + ((r + 1) + w)))), ?_, ?_⟩
  · rw [wichmannGapsR_length]; omega
  · unfold wichmannGapsR
    rw [take_append_of_len _ _ r (1 + (r + (s + ((r + 1) + w)))) (by simp)]
    rw [take_append_of_len _ _ 1 (r + (s + ((r + 1) + w))) rfl]
    rw [take_append_of_len _ _ r (s + ((r + 1) + w)) (by simp)]
    rw [take_append_of_len _ _ s ((r + 1) + w) (by simp)]
    rw [take_append_of_len _ _ (r + 1) w (by simp)]
    rw [take_replicate_le r w 1 hw]
    simp only [List.sum_append, sum_replicate_nat, List.sum_cons, List.sum_nil]
    have hmul : (r + 1) * (2 * r + 1) = r * (2 * r + 1) + 1 * (2 * r + 1) := by
      rw [Nat.add_mul]
    have hb3 := b3_eq_period_mul r s
    omega

private def witnessLemmaA (r s z alpha : ℕ) : ℕ × ℕ :=
  let p := 4 * r + 3
  let b1 := (r + 1) * (2 * r + 1)
  let b2 := b1 + s * p
  if z ≤ s then
    (b1 + z * p, (r + 1 - alpha) * (2 * r + 1))
  else
    let k := z - s
    (b2 + k * (2 * r + 2), (r + 1 - (alpha + k)) * (2 * r + 1))

private theorem witnessLemmaA_sound (r s z alpha : ℕ)
    (halpha : alpha ≤ r + 1) (hz : z + alpha ≤ r + 1 + s) :
    IsMark (wichmannGapsR r s) (witnessLemmaA r s z alpha).1 ∧
      IsMark (wichmannGapsR r s) (witnessLemmaA r s z alpha).2 ∧
      (witnessLemmaA r s z alpha).1 - (witnessLemmaA r s z alpha).2 =
        z * (4 * r + 3) + alpha * (2 * r + 1) := by
  unfold witnessLemmaA
  dsimp only
  if hzs : z ≤ s then
    simp only [hzs, ↓reduceIte]
    refine ⟨mem_marks_D r s z hzs, mem_marks_C r s (r + 1 - alpha) (by omega), ?_⟩
    have hadd := add_sub_mul_of_le (r + 1) alpha (2 * r + 1) halpha
    omega
  else
    simp only [hzs, ↓reduceIte]
    have hk : z - s ≤ r + 1 := by omega
    have hak : alpha + (z - s) ≤ r + 1 := by omega
    refine ⟨mem_marks_E r s (z - s) hk, mem_marks_C r s (r + 1 - (alpha + (z - s))) (by omega), ?_⟩
    have hadd := add_sub_mul_of_le (r + 1) (alpha + (z - s)) (2 * r + 1) hak
    have hsplit : (alpha + (z - s)) * (2 * r + 1) =
        alpha * (2 * r + 1) + (z - s) * (2 * r + 1) := by
      rw [Nat.add_mul]
    have hpair : (z - s) * (2 * r + 1) + (z - s) * (2 * r + 2) = (z - s) * (4 * r + 3) := by
      rw [← Nat.mul_add]
      have h43 : (2 * r + 1) + (2 * r + 2) = 4 * r + 3 := by omega
      rw [h43]
    have hsum : s * (4 * r + 3) + (z - s) * (4 * r + 3) = z * (4 * r + 3) := by
      rw [← Nat.add_mul]
      have hsz : s + (z - s) = z := by omega
      rw [hsz]
    omega

private def witnessLemmaB (r s z beta : ℕ) : ℕ × ℕ :=
  let p := 4 * r + 3
  let b1 := (r + 1) * (2 * r + 1)
  let b2 := b1 + s * p
  if z ≤ s then
    (b2 + beta * (2 * r + 2), b1 + (s - z) * p)
  else
    let k := z - s
    (b2 + (beta + k) * (2 * r + 2), (r + 1 - k) * (2 * r + 1))

private theorem witnessLemmaB_sound (r s z beta : ℕ)
    (hbeta : beta ≤ r + 1) (hz : z + beta ≤ r + 1 + s) :
    IsMark (wichmannGapsR r s) (witnessLemmaB r s z beta).1 ∧
      IsMark (wichmannGapsR r s) (witnessLemmaB r s z beta).2 ∧
      (witnessLemmaB r s z beta).1 - (witnessLemmaB r s z beta).2 =
        z * (4 * r + 3) + beta * (2 * r + 2) := by
  unfold witnessLemmaB
  dsimp only
  if hzs : z ≤ s then
    simp only [hzs, ↓reduceIte]
    refine ⟨mem_marks_E r s beta hbeta, mem_marks_D r s (s - z) (by omega), ?_⟩
    have hadd := add_sub_mul_of_le s z (4 * r + 3) hzs
    omega
  else
    simp only [hzs, ↓reduceIte]
    have hk : z - s ≤ r + 1 := by omega
    have hbk : beta + (z - s) ≤ r + 1 := by omega
    refine ⟨mem_marks_E r s (beta + (z - s)) hbk, mem_marks_C r s (r + 1 - (z - s)) (by omega), ?_⟩
    have hadd := add_sub_mul_of_le (r + 1) (z - s) (2 * r + 1) hk
    have hsplit : (beta + (z - s)) * (2 * r + 2) =
        beta * (2 * r + 2) + (z - s) * (2 * r + 2) := by
      rw [Nat.add_mul]
    have hpair : (z - s) * (2 * r + 1) + (z - s) * (2 * r + 2) = (z - s) * (4 * r + 3) := by
      rw [← Nat.mul_add]
      have h43 : (2 * r + 1) + (2 * r + 2) = 4 * r + 3 := by omega
      rw [h43]
    have hsum : s * (4 * r + 3) + (z - s) * (4 * r + 3) = z * (4 * r + 3) := by
      rw [← Nat.add_mul]
      have hsz : s + (z - s) = z := by omega
      rw [hsz]
    omega

private theorem zone2_quot_bounds (p b1 d q bq rem uMax : ℕ)
    (hdiv : p * q + rem = d)
    (hbase_eq : bq * p + rem ≤ b1 + p - 1)
    (hd_gt : b1 < d)
    (hd_lt : d < (bq + uMax + 1) * p + rem) :
    bq ≤ q ∧ q - bq ≤ uMax := by
  have hpq : q * p + rem = d := by rw [Nat.mul_comm]; exact hdiv
  constructor
  · exact if hle : bq ≤ q then hle else False.elim (by
      have h1 : q + 1 ≤ bq := by omega
      have h2 : (q + 1) * p ≤ bq * p := Nat.mul_le_mul_right p h1
      have h3 : (q + 1) * p = q * p + p := by rw [Nat.add_mul, Nat.one_mul]
      omega)
  · exact if hle : q - bq ≤ uMax then hle else False.elim (by
      have h1 : bq + uMax + 1 ≤ q := by omega
      have h2 : (bq + uMax + 1) * p ≤ q * p := Nat.mul_le_mul_right p h1
      omega)

private theorem base_plus_bound_ge_b2_left (r s param : ℕ) (hp : param ≤ r + 1) :
    (r + 1) * (2 * r + 1) + s * (4 * r + 3) ≤
      param * (2 * r + 1) + (r + 2 - param + s) * (4 * r + 3) := by
  have hsplit : (r + 2 - param + s) * (4 * r + 3) =
      (r + 2 - param) * (4 * r + 3) + s * (4 * r + 3) := by
    rw [Nat.add_mul]
  have hge : (r + 2 - param) * (2 * r + 1) ≤ (r + 2 - param) * (4 * r + 3) :=
    Nat.mul_le_mul_left (r + 2 - param) (by omega)
  have hsum : param * (2 * r + 1) + (r + 2 - param) * (2 * r + 1) = (r + 2) * (2 * r + 1) := by
    rw [← Nat.add_mul]
    have hc : param + (r + 2 - param) = r + 2 := by omega
    rw [hc]
  have hr2 : (r + 2) * (2 * r + 1) = (r + 1) * (2 * r + 1) + 1 * (2 * r + 1) := by
    have h : r + 2 = (r + 1) + 1 := by omega
    rw [h, Nat.add_mul]
  omega

private theorem base_plus_bound_ge_b2_right (r s param : ℕ) (hp : param ≤ r + 1) :
    (r + 1) * (2 * r + 1) + s * (4 * r + 3) ≤
      param * (2 * r + 2) + (r + 2 - param + s) * (4 * r + 3) := by
  have hle : param * (2 * r + 1) ≤ param * (2 * r + 2) :=
    Nat.mul_le_mul_left param (by omega)
  have hleft := base_plus_bound_ge_b2_left r s param hp
  omega

private theorem mul_two_r_plus_two (k r : ℕ) :
    k * (2 * r + 2) = k * (2 * r + 1) + k := by
  have h1 : 2 * r + 2 = (2 * r + 1) + 1 := by omega
  rw [h1, Nat.mul_add, Nat.mul_one]

private theorem even_b1_decomp (h : ℕ) :
    (2 * h + 1) * (4 * h + 1) = h * (8 * h + 3) + (3 * h + 1) := by
  have h1 : (2 * h + 1) * (4 * h + 1) = 2 * h * (4 * h + 1) + 1 * (4 * h + 1) := by
    rw [Nat.add_mul]
  have h2 : 2 * h * (4 * h + 1) = h * (8 * h + 2) := by
    calc 2 * h * (4 * h + 1) = h * 2 * (4 * h + 1) := by rw [Nat.mul_comm 2 h]
      _ = h * (2 * (4 * h + 1)) := by rw [Nat.mul_assoc]
      _ = h * (8 * h + 2) := by
        have h24 : 2 * (4 * h + 1) = 8 * h + 2 := by omega
        rw [h24]
  have h3 : h * (8 * h + 3) = h * (8 * h + 2) + h * 1 := by
    have hs : 8 * h + 3 = (8 * h + 2) + 1 := by omega
    rw [hs, Nat.mul_add]
  omega

private theorem even_r1_mul_2r2 (h : ℕ) :
    (2 * h + 1) * (4 * h + 2) = h * (8 * h + 3) + (5 * h + 2) := by
  have h0 := mul_two_r_plus_two (2 * h + 1) (2 * h)
  have h41 : 2 * (2 * h) + 1 = 4 * h + 1 := by omega
  have h42 : 2 * (2 * h) + 2 = 4 * h + 2 := by omega
  rw [h41, h42] at h0
  have hb1 := even_b1_decomp h
  omega

private theorem odd_b1_decomp (h : ℕ) :
    (2 * h + 2) * (4 * h + 3) = h * (8 * h + 7) + (7 * h + 6) := by
  have h1 : (2 * h + 2) * (4 * h + 3) = 2 * h * (4 * h + 3) + 2 * (4 * h + 3) := by
    rw [Nat.add_mul]
  have h2 : 2 * h * (4 * h + 3) = h * (8 * h + 6) := by
    calc 2 * h * (4 * h + 3) = h * 2 * (4 * h + 3) := by rw [Nat.mul_comm 2 h]
      _ = h * (2 * (4 * h + 3)) := by rw [Nat.mul_assoc]
      _ = h * (8 * h + 6) := by
        have h26 : 2 * (4 * h + 3) = 8 * h + 6 := by omega
        rw [h26]
  have h3 : h * (8 * h + 7) = h * (8 * h + 6) + h * 1 := by
    have hs : 8 * h + 7 = (8 * h + 6) + 1 := by omega
    rw [hs, Nat.mul_add]
  omega

private theorem odd_r1_mul_2r2 (h : ℕ) :
    (2 * h + 2) * (4 * h + 4) = (h + 1) * (8 * h + 7) + (h + 1) := by
  have h0 := mul_two_r_plus_two (2 * h + 2) (2 * h + 1)
  have h43 : 2 * (2 * h + 1) + 1 = 4 * h + 3 := by omega
  have h44 : 2 * (2 * h + 1) + 2 = 4 * h + 4 := by omega
  rw [h43, h44] at h0
  have hb1 := odd_b1_decomp h
  have hp : (h + 1) * (8 * h + 7) = h * (8 * h + 7) + 1 * (8 * h + 7) := by
    rw [Nat.add_mul]
  omega

private theorem two_j_mul_2r2 (j r : ℕ) :
    (2 * j) * (2 * r + 2) = j * (4 * r + 3) + j := by
  calc (2 * j) * (2 * r + 2) = j * 2 * (2 * r + 2) := by rw [Nat.mul_comm 2 j]
    _ = j * (2 * (2 * r + 2)) := by rw [Nat.mul_assoc]
    _ = j * ((4 * r + 3) + 1) := by
      have h1 : 2 * (2 * r + 2) = (4 * r + 3) + 1 := by omega
      rw [h1]
    _ = j * (4 * r + 3) + j := by rw [Nat.mul_add, Nat.mul_one]

private theorem odd_j_mul_2r2 (j r : ℕ) :
    (2 * j + 1) * (2 * r + 2) = j * (4 * r + 3) + (2 * r + 2 + j) := by
  rw [Nat.add_mul, Nat.one_mul, two_j_mul_2r2]
  omega

private theorem odd_j_mul_2r1 (j r : ℕ) (hj : j ≤ 2 * r + 1) :
    (2 * j + 1) * (2 * r + 1) = j * (4 * r + 3) + (2 * r + 1 - j) := by
  rw [Nat.add_mul, Nat.one_mul]
  have h2j : (2 * j) * (2 * r + 1) + j = j * (4 * r + 3) := by
    calc (2 * j) * (2 * r + 1) + j = j * 2 * (2 * r + 1) + j * 1 := by
          rw [Nat.mul_comm 2 j, Nat.mul_one]
      _ = j * (2 * (2 * r + 1) + 1) := by rw [Nat.mul_assoc, ← Nat.mul_add]
      _ = j * (4 * r + 3) := by
          have h43 : 2 * (2 * r + 1) + 1 = 4 * r + 3 := by omega
          rw [h43]
  omega

private theorem even_j_mul_2r1 (j r : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 4 * r + 3) :
    (2 * j) * (2 * r + 1) = (j - 1) * (4 * r + 3) + (4 * r + 3 - j) := by
  have h2j : (2 * j) * (2 * r + 1) + j = j * (4 * r + 3) := by
    calc (2 * j) * (2 * r + 1) + j = j * 2 * (2 * r + 1) + j * 1 := by
          rw [Nat.mul_comm 2 j, Nat.mul_one]
      _ = j * (2 * (2 * r + 1) + 1) := by rw [Nat.mul_assoc, ← Nat.mul_add]
      _ = j * (4 * r + 3) := by
          have h43 : 2 * (2 * r + 1) + 1 = 4 * r + 3 := by omega
          rw [h43]
  have hsplit : j * (4 * r + 3) = (j - 1) * (4 * r + 3) + 1 * (4 * r + 3) := by
    have hj : j = (j - 1) + 1 := by omega
    conv => lhs; rw [hj]
    rw [Nat.add_mul]
  omega

private def wichmannWitness (r s d : ℕ) : ℕ × ℕ :=
  let p := 4 * r + 3
  let b1 := (r + 1) * (2 * r + 1)
  let b2 := b1 + s * p
  let b3 := (r + s + 1) * p
  if d ≤ b1 then
    if d ≤ r then
      (d, 0)
    else
      let m := d / (2 * r + 1)
      let u := d % (2 * r + 1)
      if u = 0 then
        (m * (2 * r + 1), 0)
      else if r + 1 ≤ u then
        ((m + 1) * (2 * r + 1), 2 * r + 1 - u)
      else if m ≤ u then
        (b3 + (u - m), b2 + (r + 1 - m) * (2 * r + 2))
      else
        let c0 := m - u
        let v0 := u
        if v0 ≤ c0 then
          witnessLemmaA r s v0 (c0 - v0)
        else
          witnessLemmaB r s c0 (v0 - c0)
  else if b3 - r ≤ d then
    if b3 ≤ d then
      (d, 0)
    else
      (b3, b3 - d)
  else if b2 ≤ d then
    let x := d - b2
    let m := x / (2 * r + 2)
    let u := x % (2 * r + 2)
    if u = 0 then
      (b2 + m * (2 * r + 2), 0)
    else if r + 2 ≤ u then
      (b2 + (m + 1) * (2 * r + 2), 2 * r + 2 - u)
    else if r + 1 ≤ m + u then
      let w := m + u - (r + 1)
      (b3 + w, (r + 1 - m) * (2 * r + 1))
    else
      (b2 + (m + u) * (2 * r + 2), u * (2 * r + 1))
  else
    let q := d / p
    let rem := d % p
    if r % 2 = 0 then
      let h := r / 2
      if rem ≤ h then
        witnessLemmaB r s (q - rem) (2 * rem)
      else if rem ≤ 3 * h then
        let a := 3 * h + 1 - rem
        let u := q - h
        (b1 + u * p, a)
      else if rem ≤ 4 * h + 1 then
        let j := 4 * h + 1 - rem
        witnessLemmaA r s (q - j) (2 * j + 1)
      else if rem ≤ 5 * h + 2 then
        let j := rem - (4 * h + 2)
        witnessLemmaB r s (q - j) (2 * j + 1)
      else if rem ≤ 7 * h + 2 then
        let w := rem - (5 * h + 2)
        let u := q - h
        (b3 + w, b1 + (s - u) * p)
      else
        let j := 8 * h + 3 - rem
        witnessLemmaA r s (q - (j - 1)) (2 * j)
    else
      let h := r / 2
      if rem ≤ h + 1 then
        witnessLemmaB r s (q - rem) (2 * rem)
      else if rem ≤ 3 * h + 2 then
        let w := rem - (h + 1)
        let u := q - (h + 1)
        (b3 + w, b1 + (s - u) * p)
      else if rem ≤ 4 * h + 3 then
        let j := 4 * h + 3 - rem
        witnessLemmaA r s (q - j) (2 * j + 1)
      else if rem ≤ 5 * h + 4 then
        let j := rem - (4 * h + 4)
        witnessLemmaB r s (q - j) (2 * j + 1)
      else if rem ≤ 7 * h + 5 then
        let a := 7 * h + 6 - rem
        let u := q - h
        (b1 + u * p, a)
      else
        let j := 8 * h + 7 - rem
        witnessLemmaA r s (q - (j - 1)) (2 * j)

private theorem zone2_case_A (r s d c bq : ℕ)
    (hd_gt : (r + 1) * (2 * r + 1) < d)
    (hd_lt : d < (r + 1) * (2 * r + 1) + s * (4 * r + 3))
    (hc : c ≤ r + 1)
    (hbase : c * (2 * r + 1) = bq * (4 * r + 3) + d % (4 * r + 3)) :
    IsMark (wichmannGapsR r s) (witnessLemmaA r s (d / (4 * r + 3) - bq) c).1 ∧
      IsMark (wichmannGapsR r s) (witnessLemmaA r s (d / (4 * r + 3) - bq) c).2 ∧
      (witnessLemmaA r s (d / (4 * r + 3) - bq) c).1 -
        (witnessLemmaA r s (d / (4 * r + 3) - bq) c).2 = d := by
  have hdiv : (4 * r + 3) * (d / (4 * r + 3)) + d % (4 * r + 3) = d :=
    Nat.div_add_mod d (4 * r + 3)
  have hdiv_c : (d / (4 * r + 3)) * (4 * r + 3) + d % (4 * r + 3) = d := by
    rw [Nat.mul_comm]; exact hdiv
  have hle_b1 : c * (2 * r + 1) ≤ (r + 1) * (2 * r + 1) := Nat.mul_le_mul_right _ hc
  have hhi_b2 := base_plus_bound_ge_b2_left r s c hc
  have hhi_eq : (bq + (r + 1 + s - c) + 1) * (4 * r + 3) + d % (4 * r + 3) =
      c * (2 * r + 1) + (r + 2 - c + s) * (4 * r + 3) := by
    have hidx : bq + (r + 1 + s - c) + 1 = bq + (r + 2 - c + s) := by omega
    rw [hidx, Nat.add_mul]
    omega
  have hqb := zone2_quot_bounds (4 * r + 3) ((r + 1) * (2 * r + 1)) d
    (d / (4 * r + 3)) bq (d % (4 * r + 3)) (r + 1 + s - c)
    hdiv (by omega) hd_gt (by omega)
  have hA := witnessLemmaA_sound r s (d / (4 * r + 3) - bq) c hc (by omega)
  refine ⟨hA.1, hA.2.1, ?_⟩
  have hqp : (d / (4 * r + 3) - bq) * (4 * r + 3) + bq * (4 * r + 3) =
      (d / (4 * r + 3)) * (4 * r + 3) :=
    add_sub_mul_of_le (d / (4 * r + 3)) bq (4 * r + 3) hqb.1
  rw [hA.2.2]
  omega

private theorem zone2_case_B (r s d v bq : ℕ)
    (hd_gt : (r + 1) * (2 * r + 1) < d)
    (hd_lt : d < (r + 1) * (2 * r + 1) + s * (4 * r + 3))
    (hv : v ≤ r + 1)
    (hbase : v * (2 * r + 2) = bq * (4 * r + 3) + d % (4 * r + 3)) :
    IsMark (wichmannGapsR r s) (witnessLemmaB r s (d / (4 * r + 3) - bq) v).1 ∧
      IsMark (wichmannGapsR r s) (witnessLemmaB r s (d / (4 * r + 3) - bq) v).2 ∧
      (witnessLemmaB r s (d / (4 * r + 3) - bq) v).1 -
        (witnessLemmaB r s (d / (4 * r + 3) - bq) v).2 = d := by
  have hdiv : (4 * r + 3) * (d / (4 * r + 3)) + d % (4 * r + 3) = d :=
    Nat.div_add_mod d (4 * r + 3)
  have hdiv_c : (d / (4 * r + 3)) * (4 * r + 3) + d % (4 * r + 3) = d := by
    rw [Nat.mul_comm]; exact hdiv
  have hle_r12 : v * (2 * r + 2) ≤ (r + 1) * (2 * r + 2) := Nat.mul_le_mul_right _ hv
  have hr12 := mul_two_r_plus_two (r + 1) r
  have hhi_b2 := base_plus_bound_ge_b2_right r s v hv
  have hhi_eq : (bq + (r + 1 + s - v) + 1) * (4 * r + 3) + d % (4 * r + 3) =
      v * (2 * r + 2) + (r + 2 - v + s) * (4 * r + 3) := by
    have hidx : bq + (r + 1 + s - v) + 1 = bq + (r + 2 - v + s) := by omega
    rw [hidx, Nat.add_mul]
    omega
  have hqb := zone2_quot_bounds (4 * r + 3) ((r + 1) * (2 * r + 1)) d
    (d / (4 * r + 3)) bq (d % (4 * r + 3)) (r + 1 + s - v)
    hdiv (by omega) hd_gt (by omega)
  have hB := witnessLemmaB_sound r s (d / (4 * r + 3) - bq) v hv (by omega)
  refine ⟨hB.1, hB.2.1, ?_⟩
  have hqp : (d / (4 * r + 3) - bq) * (4 * r + 3) + bq * (4 * r + 3) =
      (d / (4 * r + 3)) * (4 * r + 3) :=
    add_sub_mul_of_le (d / (4 * r + 3)) bq (4 * r + 3) hqb.1
  rw [hB.2.2]
  omega

private theorem zone2_case_DA (r s d a bq : ℕ)
    (hd_gt : (r + 1) * (2 * r + 1) < d)
    (hd_lt : d < (r + 1) * (2 * r + 1) + s * (4 * r + 3))
    (ha : a ≤ r)
    (hbase : (r + 1) * (2 * r + 1) - a = bq * (4 * r + 3) + d % (4 * r + 3)) :
    IsMark (wichmannGapsR r s)
        ((r + 1) * (2 * r + 1) + (d / (4 * r + 3) - bq) * (4 * r + 3)) ∧
      IsMark (wichmannGapsR r s) a ∧
      ((r + 1) * (2 * r + 1) + (d / (4 * r + 3) - bq) * (4 * r + 3)) - a = d := by
  have hdiv : (4 * r + 3) * (d / (4 * r + 3)) + d % (4 * r + 3) = d :=
    Nat.div_add_mod d (4 * r + 3)
  have hdiv_c : (d / (4 * r + 3)) * (4 * r + 3) + d % (4 * r + 3) = d := by
    rw [Nat.mul_comm]; exact hdiv
  have ha_le_b1 : a ≤ (r + 1) * (2 * r + 1) := by
    have h1 : 1 * (2 * r + 1) ≤ (r + 1) * (2 * r + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hhi_eq : (bq + s + 1) * (4 * r + 3) + d % (4 * r + 3) =
      ((r + 1) * (2 * r + 1) - a) + s * (4 * r + 3) + (4 * r + 3) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have hqb := zone2_quot_bounds (4 * r + 3) ((r + 1) * (2 * r + 1)) d
    (d / (4 * r + 3)) bq (d % (4 * r + 3)) s hdiv (by omega) hd_gt (by omega)
  refine ⟨mem_marks_D r s (d / (4 * r + 3) - bq) hqb.2, mem_marks_A r s a ha, ?_⟩
  have hqp : (d / (4 * r + 3) - bq) * (4 * r + 3) + bq * (4 * r + 3) =
      (d / (4 * r + 3)) * (4 * r + 3) :=
    add_sub_mul_of_le (d / (4 * r + 3)) bq (4 * r + 3) hqb.1
  omega

private theorem zone2_case_FwD (r s d w bq : ℕ)
    (hd_gt : (r + 1) * (2 * r + 1) < d)
    (hd_lt : d < (r + 1) * (2 * r + 1) + s * (4 * r + 3))
    (hw : w ≤ r)
    (hbase : (r + 1) * (2 * r + 2) + w = bq * (4 * r + 3) + d % (4 * r + 3)) :
    IsMark (wichmannGapsR r s) ((r + s + 1) * (4 * r + 3) + w) ∧
      IsMark (wichmannGapsR r s)
        ((r + 1) * (2 * r + 1) + (s - (d / (4 * r + 3) - bq)) * (4 * r + 3)) ∧
      ((r + s + 1) * (4 * r + 3) + w) -
        ((r + 1) * (2 * r + 1) + (s - (d / (4 * r + 3) - bq)) * (4 * r + 3)) = d := by
  have hdiv : (4 * r + 3) * (d / (4 * r + 3)) + d % (4 * r + 3) = d :=
    Nat.div_add_mod d (4 * r + 3)
  have hdiv_c : (d / (4 * r + 3)) * (4 * r + 3) + d % (4 * r + 3) = d := by
    rw [Nat.mul_comm]; exact hdiv
  have hr12 := mul_two_r_plus_two (r + 1) r
  have hhi_eq : (bq + s + 1) * (4 * r + 3) + d % (4 * r + 3) =
      ((r + 1) * (2 * r + 2) + w) + s * (4 * r + 3) + (4 * r + 3) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have hqb := zone2_quot_bounds (4 * r + 3) ((r + 1) * (2 * r + 1)) d
    (d / (4 * r + 3)) bq (d % (4 * r + 3)) s hdiv (by omega) hd_gt (by omega)
  refine ⟨mem_marks_F r s w hw, mem_marks_D r s (s - (d / (4 * r + 3) - bq)) (by omega), ?_⟩
  have hb3_eq := b3_eq_period_mul r s
  have hadd := add_sub_mul_of_le s (d / (4 * r + 3) - bq) (4 * r + 3) hqb.2
  have hqp : (d / (4 * r + 3) - bq) * (4 * r + 3) + bq * (4 * r + 3) =
      (d / (4 * r + 3)) * (4 * r + 3) :=
    add_sub_mul_of_le (d / (4 * r + 3)) bq (4 * r + 3) hqb.1
  omega

private theorem zone1_inner (r s d m u : ℕ)
    (hdr : ¬ d ≤ r)
    (hd : d ≤ (r + 1) * (2 * r + 1))
    (hdiv : m * (2 * r + 1) + u = d)
    (hu_lt : u < 2 * r + 1) :
    let pair :=
      if u = 0 then
        (m * (2 * r + 1), 0)
      else if r + 1 ≤ u then
        ((m + 1) * (2 * r + 1), 2 * r + 1 - u)
      else if m ≤ u then
        ((r + s + 1) * (4 * r + 3) + (u - m),
          (r + 1) * (2 * r + 1) + s * (4 * r + 3) + (r + 1 - m) * (2 * r + 2))
      else if u ≤ m - u then
        witnessLemmaA r s u (m - u - u)
      else
        witnessLemmaB r s (m - u) (u - (m - u))
    IsMark (wichmannGapsR r s) pair.1 ∧
      IsMark (wichmannGapsR r s) pair.2 ∧
      pair.1 - pair.2 = d := by
  dsimp only
  have hm_le_r1 : m ≤ r + 1 := by
    exact if hle : m ≤ r + 1 then hle else False.elim (by
      have h1 : r + 2 ≤ m := by omega
      have h2 : (r + 2) * (2 * r + 1) ≤ m * (2 * r + 1) := Nat.mul_le_mul_right _ h1
      have h3 : (r + 2) * (2 * r + 1) = (r + 1) * (2 * r + 1) + 1 * (2 * r + 1) := by
        have hr : r + 2 = (r + 1) + 1 := by omega
        rw [hr, Nat.add_mul]
      omega)
  if hu0 : u = 0 then
    simp only [hu0, ↓reduceIte]
    exact ⟨mem_marks_C r s m hm_le_r1, mem_marks_A r s 0 (by omega), by omega⟩
  else
    simp only [hu0, ↓reduceIte]
    have hm_le_r : m ≤ r := by
      exact if hle : m ≤ r then hle else False.elim (by
        have hm_eq : m = r + 1 := by omega
        have hmul_eq : m * (2 * r + 1) = (r + 1) * (2 * r + 1) := by rw [hm_eq]
        omega)
    if hur : r + 1 ≤ u then
      simp only [hur, ↓reduceIte]
      refine ⟨mem_marks_C r s (m + 1) (by omega), mem_marks_A r s (2 * r + 1 - u) (by omega), ?_⟩
      have h1 : (m + 1) * (2 * r + 1) = m * (2 * r + 1) + 1 * (2 * r + 1) := by
        rw [Nat.add_mul]
      omega
    else
      simp only [hur, ↓reduceIte]
      if hmu : m ≤ u then
        simp only [hmu, ↓reduceIte]
        refine ⟨mem_marks_F r s (u - m) (by omega),
          mem_marks_E r s (r + 1 - m) (by omega), ?_⟩
        have hb3 := b3_eq_period_mul r s
        have hadd := add_sub_mul_of_le (r + 1) m (2 * r + 2) (by omega)
        have hm2 := mul_two_r_plus_two m r
        omega
      else
        simp only [hmu, ↓reduceIte]
        have hcv : (m - u) * (2 * r + 1) + u * (2 * r + 2) = d := by
          have hadd := add_sub_mul_of_le m u (2 * r + 1) (by omega)
          have hu2 := mul_two_r_plus_two u r
          omega
        if hvc : u ≤ m - u then
          simp only [hvc, ↓reduceIte]
          have hA := witnessLemmaA_sound r s u (m - u - u) (by omega) (by omega)
          refine ⟨hA.1, hA.2.1, ?_⟩
          have hrew : u * (4 * r + 3) + (m - u - u) * (2 * r + 1) =
              (m - u) * (2 * r + 1) + u * (2 * r + 2) := by
            have h43 : u * (4 * r + 3) = u * (2 * r + 1) + u * (2 * r + 2) := by
              have hp : 4 * r + 3 = (2 * r + 1) + (2 * r + 2) := by omega
              rw [hp, Nat.mul_add]
            have hsum := add_sub_mul_of_le (m - u) u (2 * r + 1) hvc
            omega
          rw [hA.2.2]
          omega
        else
          simp only [hvc, ↓reduceIte]
          have hB := witnessLemmaB_sound r s (m - u) (u - (m - u)) (by omega) (by omega)
          refine ⟨hB.1, hB.2.1, ?_⟩
          have hrew : (m - u) * (4 * r + 3) + (u - (m - u)) * (2 * r + 2) =
              (m - u) * (2 * r + 1) + u * (2 * r + 2) := by
            have h43 : (m - u) * (4 * r + 3) = (m - u) * (2 * r + 1) + (m - u) * (2 * r + 2) := by
              have hp : 4 * r + 3 = (2 * r + 1) + (2 * r + 2) := by omega
              rw [hp, Nat.mul_add]
            have hsum := add_sub_mul_of_le u (m - u) (2 * r + 2) (by omega)
            omega
          rw [hB.2.2]
          omega

private theorem witness_zone1_sound (r s d : ℕ) (hd : d ≤ (r + 1) * (2 * r + 1)) :
    let b1 := (r + 1) * (2 * r + 1)
    let p := 4 * r + 3
    let b2 := b1 + s * p
    let b3 := (r + s + 1) * p
    let pair :=
      if d ≤ r then
        (d, 0)
      else
        let m := d / (2 * r + 1)
        let u := d % (2 * r + 1)
        if u = 0 then
          (m * (2 * r + 1), 0)
        else if r + 1 ≤ u then
          ((m + 1) * (2 * r + 1), 2 * r + 1 - u)
        else if m ≤ u then
          (b3 + (u - m), b2 + (r + 1 - m) * (2 * r + 2))
        else
          let c0 := m - u
          let v0 := u
          if v0 ≤ c0 then
            witnessLemmaA r s v0 (c0 - v0)
          else
            witnessLemmaB r s c0 (v0 - c0)
    IsMark (wichmannGapsR r s) pair.1 ∧
      IsMark (wichmannGapsR r s) pair.2 ∧
      pair.1 - pair.2 = d := by
  dsimp only
  if hdr : d ≤ r then
    simp only [hdr, ↓reduceIte]
    exact ⟨mem_marks_A r s d hdr, mem_marks_A r s 0 (by omega), by omega⟩
  else
    simp only [hdr, ↓reduceIte]
    have hdiv0 : (2 * r + 1) * (d / (2 * r + 1)) + d % (2 * r + 1) = d :=
      Nat.div_add_mod d (2 * r + 1)
    have hdiv : (d / (2 * r + 1)) * (2 * r + 1) + d % (2 * r + 1) = d := by
      rw [Nat.mul_comm]; exact hdiv0
    exact zone1_inner r s d (d / (2 * r + 1)) (d % (2 * r + 1)) hdr hd hdiv
      (Nat.mod_lt d (by omega))

private theorem zone3_inner (r s d x m u : ℕ)
    (htop : ¬ (r + s + 1) * (4 * r + 3) - r ≤ d)
    (hx_eq : ((r + 1) * (2 * r + 1) + s * (4 * r + 3)) + x = d)
    (hdiv : m * (2 * r + 2) + u = x)
    (hu_lt : u < 2 * r + 2) :
    let b2 := (r + 1) * (2 * r + 1) + s * (4 * r + 3)
    let b3 := (r + s + 1) * (4 * r + 3)
    let pair :=
      if u = 0 then
        (b2 + m * (2 * r + 2), 0)
      else if r + 2 ≤ u then
        (b2 + (m + 1) * (2 * r + 2), 2 * r + 2 - u)
      else if r + 1 ≤ m + u then
        (b3 + (m + u - (r + 1)), (r + 1 - m) * (2 * r + 1))
      else
        (b2 + (m + u) * (2 * r + 2), u * (2 * r + 1))
    IsMark (wichmannGapsR r s) pair.1 ∧
      IsMark (wichmannGapsR r s) pair.2 ∧
      pair.1 - pair.2 = d := by
  dsimp only
  have hb3_eq := b3_eq_period_mul r s
  have hr_le : r ≤ (r + 1) * (2 * r + 2) := by
    have h1 : 1 * (2 * r + 2) ≤ (r + 1) * (2 * r + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hx_lt : x < (r + 1) * (2 * r + 2) - r := by omega
  have hm_le_r : m ≤ r := by
    exact if hle : m ≤ r then hle else False.elim (by
      have h1 : r + 1 ≤ m := by omega
      have h2 : (r + 1) * (2 * r + 2) ≤ m * (2 * r + 2) := Nat.mul_le_mul_right _ h1
      omega)
  if hu0 : u = 0 then
    simp only [hu0, ↓reduceIte]
    exact ⟨mem_marks_E r s m (by omega), mem_marks_A r s 0 (by omega), by omega⟩
  else
    simp only [hu0, ↓reduceIte]
    if hur : r + 2 ≤ u then
      simp only [hur, ↓reduceIte]
      refine ⟨mem_marks_E r s (m + 1) (by omega), mem_marks_A r s (2 * r + 2 - u) (by omega), ?_⟩
      have h1 : (m + 1) * (2 * r + 2) = m * (2 * r + 2) + 1 * (2 * r + 2) := by
        rw [Nat.add_mul]
      omega
    else
      simp only [hur, ↓reduceIte]
      if hmu : r + 1 ≤ m + u then
        simp only [hmu, ↓reduceIte]
        refine ⟨mem_marks_F r s (m + u - (r + 1)) (by omega),
          mem_marks_C r s (r + 1 - m) (by omega), ?_⟩
        have hadd := add_sub_mul_of_le (r + 1) m (2 * r + 1) (by omega)
        have hr12 := mul_two_r_plus_two (r + 1) r
        have hm2 := mul_two_r_plus_two m r
        omega
      else
        simp only [hmu, ↓reduceIte]
        refine ⟨mem_marks_E r s (m + u) (by omega),
          mem_marks_C r s u (by omega), ?_⟩
        have hmu_split : (m + u) * (2 * r + 2) = m * (2 * r + 2) + u * (2 * r + 2) := by
          rw [Nat.add_mul]
        have hu2 := mul_two_r_plus_two u r
        have hle_u : u * (2 * r + 1) ≤ (r + 1) * (2 * r + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega

private theorem witness_zone3_sound (r s d : ℕ)
    (hd_lo : (r + 1) * (2 * r + 1) + s * (4 * r + 3) ≤ d)
    (hd_hi : d ≤ (r + s + 1) * (4 * r + 3) + r) :
    let p := 4 * r + 3
    let b1 := (r + 1) * (2 * r + 1)
    let b2 := b1 + s * p
    let b3 := (r + s + 1) * p
    let pair :=
      if b3 - r ≤ d then
        if b3 ≤ d then
          (d, 0)
        else
          (b3, b3 - d)
      else
        let x := d - b2
        let m := x / (2 * r + 2)
        let u := x % (2 * r + 2)
        if u = 0 then
          (b2 + m * (2 * r + 2), 0)
        else if r + 2 ≤ u then
          (b2 + (m + 1) * (2 * r + 2), 2 * r + 2 - u)
        else if r + 1 ≤ m + u then
          let w := m + u - (r + 1)
          (b3 + w, (r + 1 - m) * (2 * r + 1))
        else
          (b2 + (m + u) * (2 * r + 2), u * (2 * r + 1))
    IsMark (wichmannGapsR r s) pair.1 ∧
      IsMark (wichmannGapsR r s) pair.2 ∧
      pair.1 - pair.2 = d := by
  dsimp only
  have hb3_ge_p : 4 * r + 3 ≤ (r + s + 1) * (4 * r + 3) := by
    have h1 : 1 * (4 * r + 3) ≤ (r + s + 1) * (4 * r + 3) :=
      Nat.mul_le_mul_right (4 * r + 3) (by omega)
    omega
  if htop : (r + s + 1) * (4 * r + 3) - r ≤ d then
    simp only [htop, ↓reduceIte]
    if hb3 : (r + s + 1) * (4 * r + 3) ≤ d then
      simp only [hb3, ↓reduceIte]
      have hd_eq : d = (r + s + 1) * (4 * r + 3) + (d - (r + s + 1) * (4 * r + 3)) := by omega
      have hF := mem_marks_F r s (d - (r + s + 1) * (4 * r + 3)) (by omega)
      rw [← hd_eq] at hF
      exact ⟨hF, mem_marks_A r s 0 (by omega), by omega⟩
    else
      simp only [hb3, ↓reduceIte]
      have hF := mem_marks_F r s 0 (by omega)
      simp only [Nat.add_zero] at hF
      exact ⟨hF, mem_marks_A r s ((r + s + 1) * (4 * r + 3) - d) (by omega), by omega⟩
  else
    simp only [htop, ↓reduceIte]
    have hdiv0 : (2 * r + 2) * ((d - ((r + 1) * (2 * r + 1) + s * (4 * r + 3))) / (2 * r + 2)) +
        (d - ((r + 1) * (2 * r + 1) + s * (4 * r + 3))) % (2 * r + 2) =
        d - ((r + 1) * (2 * r + 1) + s * (4 * r + 3)) :=
      Nat.div_add_mod (d - ((r + 1) * (2 * r + 1) + s * (4 * r + 3))) (2 * r + 2)
    have hdiv : ((d - ((r + 1) * (2 * r + 1) + s * (4 * r + 3))) / (2 * r + 2)) * (2 * r + 2) +
        (d - ((r + 1) * (2 * r + 1) + s * (4 * r + 3))) % (2 * r + 2) =
        d - ((r + 1) * (2 * r + 1) + s * (4 * r + 3)) := by
      rw [Nat.mul_comm]; exact hdiv0
    exact zone3_inner r s d
      (d - ((r + 1) * (2 * r + 1) + s * (4 * r + 3)))
      ((d - ((r + 1) * (2 * r + 1) + s * (4 * r + 3))) / (2 * r + 2))
      ((d - ((r + 1) * (2 * r + 1) + s * (4 * r + 3))) % (2 * r + 2))
      htop (by omega) hdiv
      (Nat.mod_lt _ (by omega))

private theorem witness_zone2_sound (r s d : ℕ)
    (hd_gt : (r + 1) * (2 * r + 1) < d)
    (hd_lt : d < (r + 1) * (2 * r + 1) + s * (4 * r + 3)) :
    let p := 4 * r + 3
    let b1 := (r + 1) * (2 * r + 1)
    let b3 := (r + s + 1) * p
    let q := d / p
    let rem := d % p
    let pair :=
      if r % 2 = 0 then
        let h := r / 2
        if rem ≤ h then
          witnessLemmaB r s (q - rem) (2 * rem)
        else if rem ≤ 3 * h then
          let a := 3 * h + 1 - rem
          let u := q - h
          (b1 + u * p, a)
        else if rem ≤ 4 * h + 1 then
          let j := 4 * h + 1 - rem
          witnessLemmaA r s (q - j) (2 * j + 1)
        else if rem ≤ 5 * h + 2 then
          let j := rem - (4 * h + 2)
          witnessLemmaB r s (q - j) (2 * j + 1)
        else if rem ≤ 7 * h + 2 then
          let w := rem - (5 * h + 2)
          let u := q - h
          (b3 + w, b1 + (s - u) * p)
        else
          let j := 8 * h + 3 - rem
          witnessLemmaA r s (q - (j - 1)) (2 * j)
      else
        let h := r / 2
        if rem ≤ h + 1 then
          witnessLemmaB r s (q - rem) (2 * rem)
        else if rem ≤ 3 * h + 2 then
          let w := rem - (h + 1)
          let u := q - (h + 1)
          (b3 + w, b1 + (s - u) * p)
        else if rem ≤ 4 * h + 3 then
          let j := 4 * h + 3 - rem
          witnessLemmaA r s (q - j) (2 * j + 1)
        else if rem ≤ 5 * h + 4 then
          let j := rem - (4 * h + 4)
          witnessLemmaB r s (q - j) (2 * j + 1)
        else if rem ≤ 7 * h + 5 then
          let a := 7 * h + 6 - rem
          let u := q - h
          (b1 + u * p, a)
        else
          let j := 8 * h + 7 - rem
          witnessLemmaA r s (q - (j - 1)) (2 * j)
    IsMark (wichmannGapsR r s) pair.1 ∧
      IsMark (wichmannGapsR r s) pair.2 ∧
      pair.1 - pair.2 = d := by
  dsimp only
  have hrem_lt : d % (4 * r + 3) < 4 * r + 3 := Nat.mod_lt d (by omega)
  if hpar : r % 2 = 0 then
    simp only [hpar, ↓reduceIte]
    let h := r / 2
    have hr_div : 2 * h + r % 2 = r := Nat.div_add_mod r 2
    have hr_eq : r = 2 * h := by omega
    have hb1_even : (r + 1) * (2 * r + 1) = h * (4 * r + 3) + (3 * h + 1) := by
      have he := even_b1_decomp h
      have hp_eq : 4 * r + 3 = 8 * h + 3 := by omega
      have h21 : 2 * r + 1 = 4 * h + 1 := by omega
      have hr1 : r + 1 = 2 * h + 1 := by omega
      rw [hr1, h21, hp_eq, he]
    have hr12_even : (r + 1) * (2 * r + 2) = h * (4 * r + 3) + (5 * h + 2) := by
      have he := even_r1_mul_2r2 h
      have hp_eq : 4 * r + 3 = 8 * h + 3 := by omega
      have h22 : 2 * r + 2 = 4 * h + 2 := by omega
      have hr1 : r + 1 = 2 * h + 1 := by omega
      rw [hr1, h22, hp_eq, he]
    if hc1 : d % (4 * r + 3) ≤ r / 2 then
      simp only [hc1, ↓reduceIte]
      exact zone2_case_B r s d (2 * (d % (4 * r + 3))) (d % (4 * r + 3)) hd_gt hd_lt
        (by omega) (two_j_mul_2r2 (d % (4 * r + 3)) r)
    else if hc2 : d % (4 * r + 3) ≤ 3 * (r / 2) then
      simp only [hc1, hc2, ↓reduceIte]
      exact zone2_case_DA r s d (3 * h + 1 - d % (4 * r + 3)) h hd_gt hd_lt
        (by omega) (by omega)
    else if hc3 : d % (4 * r + 3) ≤ 4 * (r / 2) + 1 then
      simp only [hc1, hc2, hc3, ↓reduceIte]
      have h0 := odd_j_mul_2r1 (4 * h + 1 - d % (4 * r + 3)) r (by omega)
      exact zone2_case_A r s d (2 * (4 * h + 1 - d % (4 * r + 3)) + 1)
        (4 * h + 1 - d % (4 * r + 3)) hd_gt hd_lt (by omega) (by omega)
    else if hc4 : d % (4 * r + 3) ≤ 5 * (r / 2) + 2 then
      simp only [hc1, hc2, hc3, hc4, ↓reduceIte]
      have h0 := odd_j_mul_2r2 (d % (4 * r + 3) - (4 * h + 2)) r
      exact zone2_case_B r s d (2 * (d % (4 * r + 3) - (4 * h + 2)) + 1)
        (d % (4 * r + 3) - (4 * h + 2)) hd_gt hd_lt (by omega) (by omega)
    else if hc5 : d % (4 * r + 3) ≤ 7 * (r / 2) + 2 then
      simp only [hc1, hc2, hc3, hc4, hc5, ↓reduceIte]
      exact zone2_case_FwD r s d (d % (4 * r + 3) - (5 * h + 2)) h hd_gt hd_lt
        (by omega) (by omega)
    else
      simp only [hc1, hc2, hc3, hc4, hc5, ↓reduceIte]
      have h0 := even_j_mul_2r1 (8 * h + 3 - d % (4 * r + 3)) r (by omega) (by omega)
      exact zone2_case_A r s d (2 * (8 * h + 3 - d % (4 * r + 3)))
        (8 * h + 3 - d % (4 * r + 3) - 1) hd_gt hd_lt (by omega) (by omega)
  else
    simp only [hpar, ↓reduceIte]
    let h := r / 2
    have hr_div : 2 * h + r % 2 = r := Nat.div_add_mod r 2
    have hmod_lt : r % 2 < 2 := Nat.mod_lt r (by omega)
    have hr_eq : r = 2 * h + 1 := by omega
    have hb1_odd : (r + 1) * (2 * r + 1) = h * (4 * r + 3) + (7 * h + 6) := by
      have ho := odd_b1_decomp h
      have hp_eq : 4 * r + 3 = 8 * h + 7 := by omega
      have h21 : 2 * r + 1 = 4 * h + 3 := by omega
      have hr1 : r + 1 = 2 * h + 2 := by omega
      rw [hr1, h21, hp_eq, ho]
    have hr12_odd : (r + 1) * (2 * r + 2) = (h + 1) * (4 * r + 3) + (h + 1) := by
      have ho := odd_r1_mul_2r2 h
      have hp_eq : 4 * r + 3 = 8 * h + 7 := by omega
      have h22 : 2 * r + 2 = 4 * h + 4 := by omega
      have hr1 : r + 1 = 2 * h + 2 := by omega
      rw [hr1, h22, hp_eq, ho]
    if hc1 : d % (4 * r + 3) ≤ r / 2 + 1 then
      simp only [hc1, ↓reduceIte]
      exact zone2_case_B r s d (2 * (d % (4 * r + 3))) (d % (4 * r + 3)) hd_gt hd_lt
        (by omega) (two_j_mul_2r2 (d % (4 * r + 3)) r)
    else if hc2 : d % (4 * r + 3) ≤ 3 * (r / 2) + 2 then
      simp only [hc1, hc2, ↓reduceIte]
      exact zone2_case_FwD r s d (d % (4 * r + 3) - (h + 1)) (h + 1) hd_gt hd_lt
        (by omega) (by omega)
    else if hc3 : d % (4 * r + 3) ≤ 4 * (r / 2) + 3 then
      simp only [hc1, hc2, hc3, ↓reduceIte]
      have h0 := odd_j_mul_2r1 (4 * h + 3 - d % (4 * r + 3)) r (by omega)
      exact zone2_case_A r s d (2 * (4 * h + 3 - d % (4 * r + 3)) + 1)
        (4 * h + 3 - d % (4 * r + 3)) hd_gt hd_lt (by omega) (by omega)
    else if hc4 : d % (4 * r + 3) ≤ 5 * (r / 2) + 4 then
      simp only [hc1, hc2, hc3, hc4, ↓reduceIte]
      have h0 := odd_j_mul_2r2 (d % (4 * r + 3) - (4 * h + 4)) r
      exact zone2_case_B r s d (2 * (d % (4 * r + 3) - (4 * h + 4)) + 1)
        (d % (4 * r + 3) - (4 * h + 4)) hd_gt hd_lt (by omega) (by omega)
    else if hc5 : d % (4 * r + 3) ≤ 7 * (r / 2) + 5 then
      simp only [hc1, hc2, hc3, hc4, hc5, ↓reduceIte]
      exact zone2_case_DA r s d (7 * h + 6 - d % (4 * r + 3)) h hd_gt hd_lt
        (by omega) (by omega)
    else
      simp only [hc1, hc2, hc3, hc4, hc5, ↓reduceIte]
      have h0 := even_j_mul_2r1 (8 * h + 7 - d % (4 * r + 3)) r (by omega) (by omega)
      exact zone2_case_A r s d (2 * (8 * h + 7 - d % (4 * r + 3)))
        (8 * h + 7 - d % (4 * r + 3) - 1) hd_gt hd_lt (by omega) (by omega)

private theorem wichmannWitness_sound (r s d : ℕ) (hd : d ≤ (wichmannGapsR r s).sum) :
    IsMark (wichmannGapsR r s) (wichmannWitness r s d).1 ∧
      IsMark (wichmannGapsR r s) (wichmannWitness r s d).2 ∧
      (wichmannWitness r s d).1 - (wichmannWitness r s d).2 = d := by
  rw [wichmannGapsR_sum_period_form] at hd
  unfold wichmannWitness
  dsimp only
  if h1 : d ≤ (r + 1) * (2 * r + 1) then
    simp only [h1, ↓reduceIte]
    exact witness_zone1_sound r s d h1
  else
    simp only [h1, ↓reduceIte]
    have hb3_eq := b3_eq_period_mul r s
    if htop : (r + s + 1) * (4 * r + 3) - r ≤ d then
      simp only [htop, ↓reduceIte]
      have hz3 := witness_zone3_sound r s d (by
        have hr_le : r ≤ (r + 1) * (2 * r + 2) := by
          have hm : 1 * (2 * r + 2) ≤ (r + 1) * (2 * r + 2) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        omega) hd
      dsimp only at hz3
      simp only [htop, ↓reduceIte] at hz3
      exact hz3
    else
      simp only [htop, ↓reduceIte]
      if h2 : (r + 1) * (2 * r + 1) + s * (4 * r + 3) ≤ d then
        simp only [h2, ↓reduceIte]
        have hz3 := witness_zone3_sound r s d h2 hd
        dsimp only at hz3
        simp only [htop, ↓reduceIte] at hz3
        exact hz3
      else
        simp only [h2, ↓reduceIte]
        exact witness_zone2_sound r s d (by omega) (by omega)

/-- Every Wichmann ruler `W(r, s)` is complete (`IsComplete (wichmannGaps r s)`). -/
theorem wichmannGaps_isComplete (r s : ℕ) : IsComplete (wichmannGaps r s) := by
  rw [isComplete_iff_exists_marks, wichmannGaps_eq_R]
  intro k hk
  have hw := wichmannWitness_sound r s k hk
  exact ⟨(wichmannWitness r s k).1, (wichmannWitness r s k).2, hw.1, hw.2.1, hw.2.2⟩

/-- Reversing the gap list preserves completeness of a sparse ruler. -/
theorem isComplete_reverse {g : List ℕ} (h : IsComplete g) : IsComplete g.reverse := by
  rw [isComplete_iff_exists_marks] at h ⊢
  intro k hk
  rw [sum_reverse_nat] at hk
  if hk0 : k = 0 then
    subst hk0
    exact ⟨0, 0, ⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩, rfl⟩
  else
    rcases h k hk with ⟨a, b, ⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, hab⟩
    have ha_le : (g.take i).sum ≤ g.sum := take_sum_le_sum g i
    have hb_le : (g.take j).sum ≤ g.sum := take_sum_le_sum g j
    refine ⟨g.sum - (g.take j).sum, g.sum - (g.take i).sum, ?_, ?_, ?_⟩
    · refine ⟨g.length - j, ?_, ?_⟩
      · rw [List.length_reverse]; omega
      · exact reverse_take_sum g j
    · refine ⟨g.length - i, ?_, ?_⟩
      · rw [List.length_reverse]; omega
      · exact reverse_take_sum g i
    · omega

/-- Every reflected Wichmann ruler `(wichmannGaps r s).reverse` is complete. -/
theorem wichmannGaps_reverse_isComplete (r s : ℕ) : IsComplete (wichmannGaps r s).reverse :=
  isComplete_reverse (wichmannGaps_isComplete r s)

/-- None of the five known non-Wichmann optimal ruler lengths (OEIS A349978: 1, 13, 17, 23, 58)
is attained by `wichmannGaps r s`. -/
lemma wichmannGaps_avoids_A349978 (r s : ℕ) :
    (wichmannGaps r s).sum ≠ 1 ∧
      (wichmannGaps r s).sum ≠ 13 ∧
      (wichmannGaps r s).sum ≠ 17 ∧
      (wichmannGaps r s).sum ≠ 23 ∧
      (wichmannGaps r s).sum ≠ 58 := by
  rw [wichmannGaps_sum]
  match r with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | k + 3 =>
    have hge : 4 * 3 * 5 ≤ 4 * (k + 3) * ((k + 3) + s + 2) := by
      have h1 : 4 * 3 ≤ 4 * (k + 3) := by omega
      have h2 : 5 ≤ (k + 3) + s + 2 := by omega
      exact Nat.mul_le_mul h1 h2
    omega

/-- None of the five OEIS A349978 lengths is attained by `(wichmannGaps r s).reverse`. -/
lemma wichmannGaps_reverse_avoids_A349978 (r s : ℕ) :
    (wichmannGaps r s).reverse.sum ≠ 1 ∧
      (wichmannGaps r s).reverse.sum ≠ 13 ∧
      (wichmannGaps r s).reverse.sum ≠ 17 ∧
      (wichmannGaps r s).reverse.sum ≠ 23 ∧
      (wichmannGaps r s).reverse.sum ≠ 58 := by
  rw [sum_reverse_nat]
  exact wichmannGaps_avoids_A349978 r s

/-- Shifting `(r, s + 4)` to `(r + 1, s)` preserves the segment count of `wichmannGaps`. -/
lemma wichmannGaps_length_step (r s : ℕ) :
    (wichmannGaps (r + 1) s).length = (wichmannGaps r (s + 4)).length := by
  rw [wichmannGaps_length, wichmannGaps_length]
  omega

/-- Among the two equal-segment configurations `(r, s + 4)` and `(r + 1, s)`,
`W(r + 1, s)` is strictly longer if and only if `2 * r < s` (and equal at `s = 2 * r`). -/
lemma wichmannGaps_sum_lt_step_iff (r s : ℕ) :
    (wichmannGaps r (s + 4)).sum < (wichmannGaps (r + 1) s).sum ↔ 2 * r < s := by
  rw [wichmannGaps_sum, wichmannGaps_sum]
  have ha : r + (s + 4) + 2 = (r + s) + 6 := by omega
  have hb : 4 * (r + 1) = 4 * r + 4 := by omega
  have hc : r + 1 + s + 2 = (r + s) + 3 := by omega
  rw [ha, hb, hc]
  clear ha hb hc
  simp only [Nat.add_mul, Nat.mul_add]
  omega

end SparseRuler

#print axioms SparseRuler.wichmannGaps_length
#print axioms SparseRuler.wichmannGaps_sum
#print axioms SparseRuler.wichmannGaps_isComplete
#print axioms SparseRuler.isComplete_reverse
#print axioms SparseRuler.wichmannGaps_reverse_isComplete
#print axioms SparseRuler.wichmannGaps_avoids_A349978
#print axioms SparseRuler.wichmannGaps_reverse_avoids_A349978
#print axioms SparseRuler.wichmannGaps_length_step
#print axioms SparseRuler.wichmannGaps_sum_lt_step_iff
