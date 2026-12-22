/-
OM-DEGER-chat-0f243fdb36-R1 — Erdos Problem 359 (MacMahon's Segmented Numbers, OEIS A002048)
Pure-Init Lean 4 Formal Audit & Theoretical Upgrades (No Mathlib dependency, no sorry, no decide tactic)

Contents:
1. `isMacMahon_isCSF`, `isGoodFor1FC_iff_isMacMahon`, `isMacMahon_canonical`, `macmahon_unique`,
   `macmahon_disjoint_forbidden`, `macmahon_or_forbidden`:
   Equivalence with merged upstream `FormalConjectures/ErdosProblems/359.lean` (`IsGoodFor A 1`,
   PR #8905), constructive canonical existence (repairing OM #91 Part 3's unproved inhabitability,
   OM #91 m2's Lean 4.36.0 breakage, and veira8897's unverified `findFree`), uniqueness, and
   exact complement partition `Z_{>= 1} = Im(A) \uplus F_\infty(A)`.
2. `no_periodic_csf`:
   Constructive refutation of difference-periodic consecutive-sum-free sequences (`m6` Theorem 1)
   via explicit block witness `len = 2 * M * p + 1`.
3. `csf_countSeq_step`, `csf_countSeq_four_adic_upper`, `csf_three_halves_lower`,
   `macmahon_three_halves_lower`:
   4-adic shell recurrence `countSeq A y <= countSeq A (y / 4) + (y - y / 2) + 1` proving
   `3 * countSeq A y <= 2 * y + 4 * div4Depth y` for EVERY infinite CSF sequence `A` and EVERY `y`
   (upgrading `m6` Theorem 2 from lower density `d_*(A) <= 2/3` to upper density `d^*(A) <= 2/3`,
   and proving unconditional `3 * (k + 1) <= 2 * A k + 4 * div4Depth (A k)`, i.e.
   `liminf a(n)/n >= 3/2` for A002048).
4. `macmahon_binomial_upper`, `macmahon_teori_thm4_upper`:
   Classical `A k <= k * (k + 1) / 2 + 1` and OM #91 `TEORI.md` Theorem 4 strengthening
   `A k + r <= k * (k + 1) / 2 + 1` for all `k >= 4` (`n >= 5`) and `(2*r + 1)^2 <= 8*(k + 1) - 15`.
5. `exactLen_sums_strictMono`, `exactLen_linear_upper`:
   Multiplicity-1 property and universal linear `O(k)` upper bound `(t - 1) * (A k - 1) <= t * k`
   for exact-length-`t` greedy sequences `E_t` (`m5`, including OEIS `A001651` for `t = 2` and
   `A394576` for `t = 3`).
-/

namespace Erdos359OmDegerR1Audit

/-- Sum of `len` consecutive values `A i + A (i + 1) + ... + A (i + len - 1)`. -/
def rangeSum (A : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => rangeSum A i len + A (i + len)

/-- Infinite strictly increasing consecutive-sum-free (CSF) sequence in `Z_{>= 1}`
    (Erdos Problem #839 / OM #91 `m6`). -/
structure IsCSF (A : Nat → Nat) : Prop where
  hpos : 1 ≤ A 0
  hmono : ∀ i j, i < j → A i < A j
  hvalid : ∀ k i len, 2 ≤ len → rangeSum A i len ≠ A k

/-- Prefix-bounded greedy specification of MacMahon's segmented numbers (`A 0 = 1`, OEIS A002048).
    `1 <= x` in `hleast` prevents vacuous collapse at `k = 0, x = 0`. -/
structure IsMacMahon (A : Nat → Nat) : Prop where
  h0 : A 0 = 1
  hmono : ∀ i j, i < j → A i < A j
  hvalid : ∀ k i len, 2 ≤ len → rangeSum A i len ≠ A k
  hleast : ∀ k x, 1 ≤ x → (∀ m < k, A m < x) → x < A k →
    ∃ i len, 2 ≤ len ∧ i + len ≤ k ∧ rangeSum A i len = x

/-- Unrestricted-index formulation matching merged `FormalConjectures/ErdosProblems/359.lean`
    (`IsGoodFor A 1`, PR #8905). -/
structure IsGoodFor1FC (A : Nat → Nat) : Prop where
  h0 : A 0 = 1
  hmono : ∀ i j, i < j → A i < A j
  hvalid : ∀ k i j, i < j → rangeSum A i (j - i + 1) ≠ A k
  hleast : ∀ k x, 1 ≤ x → (∀ m < k, A m < x) → x < A k →
    ∃ i j, i < j ∧ rangeSum A i (j - i + 1) = x

/-- `x` is a sum of at least two consecutive terms of `A`. -/
def IsForbidden (A : Nat → Nat) (x : Nat) : Prop :=
  ∃ i len, 2 ≤ len ∧ rangeSum A i len = x

theorem isMacMahon_isCSF {A : Nat → Nat} (hA : IsMacMahon A) : IsCSF A :=
  ⟨by have := hA.h0; omega, hA.hmono, hA.hvalid⟩

theorem strictMono_le {A : Nat → Nat} (hmono : ∀ i j, i < j → A i < A j)
    {i j : Nat} (hij : i ≤ j) : A i ≤ A j := by
  by_cases h : i = j
  · subst h; exact Nat.le_refl _
  · exact Nat.le_of_lt (hmono i j (by omega))

theorem strictMono_ge_succ_pos {A : Nat → Nat} (hpos : 1 ≤ A 0)
    (hmono : ∀ i j, i < j → A i < A j) : ∀ k, k + 1 ≤ A k
  | 0 => by omega
  | k + 1 => by
    have ih := strictMono_ge_succ_pos hpos hmono k
    have hlt := hmono k (k + 1) (by omega)
    omega

theorem strictMono_add_le {A : Nat → Nat} (hmono : ∀ i j, i < j → A i < A j)
    (i : Nat) : ∀ t, A i + t ≤ A (i + t)
  | 0 => by simp
  | t + 1 => by
    have ih := strictMono_add_le hmono i t
    have hlt := hmono (i + t) (i + (t + 1)) (by omega)
    omega

theorem rangeSum_ge_last (A : Nat → Nat) (i len : Nat) (hlen : 1 ≤ len) :
    A (i + len - 1) ≤ rangeSum A i len := by
  cases len with
  | zero => omega
  | succ m =>
    have heq : i + (m + 1) - 1 = i + m := by omega
    rw [heq]
    dsimp [rangeSum]
    omega

/-- Theorem 1: Equivalence of upstream `IsGoodFor1FC A` and `IsMacMahon A`. -/
theorem isGoodFor1FC_iff_isMacMahon (A : Nat → Nat) :
    IsGoodFor1FC A ↔ IsMacMahon A := by
  constructor
  · intro h
    refine ⟨h.h0, h.hmono, ?_, ?_⟩
    · intro k i len hlen
      have hij : i < i + len - 1 := by omega
      have hsub : (i + len - 1) - i + 1 = len := by omega
      have hv := h.hvalid k i (i + len - 1) hij
      rw [hsub] at hv
      exact hv
    · intro k x hx1 hprev hxk
      let ⟨i, j, hij, hsum⟩ := h.hleast k x hx1 hprev hxk
      refine ⟨i, j - i + 1, by omega, ?_, hsum⟩
      by_cases hle : i + (j - i + 1) ≤ k
      · exact hle
      · have hkj : k ≤ j := by omega
        have hAk : A k ≤ A j := strictMono_le h.hmono hkj
        have hlast := rangeSum_ge_last A i (j - i + 1) (by omega)
        have hj_eq : i + (j - i + 1) - 1 = j := by omega
        rw [hj_eq] at hlast
        omega
  · intro h
    refine ⟨h.h0, h.hmono, ?_, ?_⟩
    · intro k i j hij
      exact h.hvalid k i (j - i + 1) (by omega)
    · intro k x hx1 hprev hxk
      let ⟨i, len, hlen, _, hsum⟩ := h.hleast k x hx1 hprev hxk
      refine ⟨i, i + len - 1, by omega, ?_⟩
      have hsub : (i + len - 1) - i + 1 = len := by omega
      rw [hsub]
      exact hsum

theorem rangeSum_congr {A B : Nat → Nat} (i : Nat) :
    ∀ (len : Nat), (∀ t < len, A (i + t) = B (i + t)) → rangeSum A i len = rangeSum B i len
  | 0, _ => rfl
  | len + 1, h => by
    dsimp [rangeSum]
    have ih := rangeSum_congr i len (fun t ht => h t (by omega))
    have hlast := h len (by omega)
    rw [ih, hlast]

theorem macmahon_prefix_eq {A B : Nat → Nat} (hA : IsMacMahon A) (hB : IsMacMahon B) :
    ∀ n m, m < n → A m = B m
  | 0, _, hm => by omega
  | n + 1, m, hm => by
    by_cases hmn : m < n
    · exact macmahon_prefix_eq hA hB n m hmn
    · have hm_eq : m = n := by omega
      subst hm_eq
      have hprev : ∀ j < m, A j = B j := fun j hj => macmahon_prefix_eq hA hB m j hj
      have hAm1 : 1 ≤ A m := by
        have h0A := hA.h0
        have := strictMono_ge_succ_pos (by omega) hA.hmono m
        omega
      have hBm1 : 1 ≤ B m := by
        have h0B := hB.h0
        have := strictMono_ge_succ_pos (by omega) hB.hmono m
        omega
      by_cases hlt1 : A m < B m
      · have hprevB : ∀ j < m, B j < A m := by
          intro j hj
          rw [← hprev j hj]
          exact hA.hmono j m hj
        let ⟨i, len, hlen, _, hsumB⟩ := hB.hleast m (A m) hAm1 hprevB hlt1
        have hcong : rangeSum A i len = rangeSum B i len :=
          rangeSum_congr i len (fun t ht => hprev (i + t) (by omega))
        exact False.elim (hA.hvalid m i len hlen (by rw [hcong]; exact hsumB))
      · by_cases hlt2 : B m < A m
        · have hprevA : ∀ j < m, A j < B m := by
            intro j hj
            rw [hprev j hj]
            exact hB.hmono j m hj
          let ⟨i, len, hlen, _, hsumA⟩ := hA.hleast m (B m) hBm1 hprevA hlt2
          have hcong : rangeSum A i len = rangeSum B i len :=
            rangeSum_congr i len (fun t ht => hprev (i + t) (by omega))
          exact False.elim (hB.hvalid m i len hlen (by rw [← hcong]; exact hsumA))
        · omega

/-- Theorem 2: Uniqueness of MacMahon's sequence. -/
theorem macmahon_unique {A B : Nat → Nat} (hA : IsMacMahon A) (hB : IsMacMahon B) (k : Nat) :
    A k = B k :=
  macmahon_prefix_eq hA hB (k + 1) k (by omega)

/-- Theorem 3a: Disjointness of `Im(A)` and `F_infty(A)`. -/
theorem macmahon_disjoint_forbidden {A : Nat → Nat} (hA : IsMacMahon A) (x : Nat) :
    (∃ k, A k = x) → ¬ IsForbidden A x := by
  intro ⟨k, hk⟩ ⟨i, len, hlen, hsum⟩
  rw [← hk] at hsum
  exact hA.hvalid k i len hlen hsum

private theorem findFirstGeMono {A : Nat → Nat} (hmono : ∀ i j, i < j → A i < A j) (x : Nat) :
    ∀ k, x ≤ A k → ∃ m ≤ k, x ≤ A m ∧ ∀ j < m, A j < x
  | 0, hx0 => ⟨0, Nat.le_refl 0, hx0, fun _ hj => by omega⟩
  | k + 1, hx1 => by
    by_cases hxk : x ≤ A k
    · let ⟨m, hmk, hxm, hprev⟩ := findFirstGeMono hmono x k hxk
      exact ⟨m, by omega, hxm, hprev⟩
    · refine ⟨k + 1, Nat.le_refl _, hx1, ?_⟩
      intro j hj
      have hjk : A j ≤ A k := strictMono_le hmono (by omega)
      omega

/-- Theorem 3b: Exact covering `Z_{>= 1} = Im(A) \cup F_infty(A)`. -/
theorem macmahon_or_forbidden {A : Nat → Nat} (hA : IsMacMahon A) (x : Nat) (hx : 1 ≤ x) :
    (∃ k, A k = x) ∨ IsForbidden A x := by
  have hbound : x ≤ A x := by
    have h0A := hA.h0
    have h1 := strictMono_ge_succ_pos (by omega) hA.hmono x
    omega
  let ⟨m, _, hxm, hprev⟩ := findFirstGeMono hA.hmono x x hbound
  by_cases heq : x = A m
  · exact Or.inl ⟨m, heq.symm⟩
  · have hlt : x < A m := by omega
    let ⟨i, len, hlen, _, hsum⟩ := hA.hleast m x hx hprev hlt
    exact Or.inr ⟨i, len, hlen, hsum⟩

theorem forbidden_below_prefix {A : Nat → Nat} (hA : IsMacMahon A) {k x : Nat}
    (hxk : x < A k) (hforb : IsForbidden A x) :
    ∃ i len, 2 ≤ len ∧ i + len ≤ k ∧ rangeSum A i len = x := by
  let ⟨i, len, hlen, hsum⟩ := hforb
  refine ⟨i, len, hlen, ?_, hsum⟩
  by_cases hle : i + len ≤ k
  · exact hle
  · have hkl : k ≤ i + len - 1 := by omega
    have hAk : A k ≤ A (i + len - 1) := strictMono_le hA.hmono hkl
    have hlast := rangeSum_ge_last A i len (by omega)
    omega

/-! ### Constructive Canonical MacMahon Sequence -/

def hasRowSum (f : Nat → Nat) (r x : Nat) : Nat → Bool
  | 0 => false
  | c + 1 => decide (rangeSum f c (r - c) = x) || hasRowSum f r x c

def isForbiddenPrefix (f : Nat → Nat) (x : Nat) : Nat → Bool
  | 0 => false
  | m + 1 => hasRowSum f (m + 1) x m || isForbiddenPrefix f x m

theorem hasRowSum_iff (f : Nat → Nat) (r x m : Nat) :
    hasRowSum f r x m = true ↔ ∃ c < m, rangeSum f c (r - c) = x := by
  induction m with
  | zero =>
    dsimp [hasRowSum]
    constructor
    · intro h; cases h
    · intro ⟨_, hc, _⟩; omega
  | succ m ih =>
    dsimp [hasRowSum]
    constructor
    · intro h
      cases hd : decide (rangeSum f m (r - m) = x) with
      | true => exact ⟨m, by omega, of_decide_eq_true hd⟩
      | false =>
        rw [hd] at h
        let ⟨c, hc, heq⟩ := ih.mp h
        exact ⟨c, by omega, heq⟩
    · intro ⟨c, hc, heq⟩
      by_cases hcm : c = m
      · subst hcm
        have hd : decide (rangeSum f c (r - c) = x) = true := decide_eq_true heq
        rw [hd]; rfl
      · have h1 := ih.mpr ⟨c, by omega, heq⟩
        rw [h1]
        cases decide (rangeSum f m (r - m) = x) <;> rfl

theorem isForbiddenPrefix_iff (f : Nat → Nat) (x k : Nat) :
    isForbiddenPrefix f x k = true ↔
      ∃ i len, 2 ≤ len ∧ i + len ≤ k ∧ rangeSum f i len = x := by
  induction k with
  | zero =>
    dsimp [isForbiddenPrefix]
    constructor
    · intro h; cases h
    · intro ⟨_, _, _, hik, _⟩; omega
  | succ m ih =>
    dsimp [isForbiddenPrefix]
    constructor
    · intro h
      cases hr : hasRowSum f (m + 1) x m with
      | true =>
        let ⟨c, hc, heq⟩ := (hasRowSum_iff f (m + 1) x m).mp hr
        exact ⟨c, m + 1 - c, by omega, by omega, heq⟩
      | false =>
        rw [hr] at h
        let ⟨i, len, hlen, hik, heq⟩ := ih.mp h
        exact ⟨i, len, hlen, by omega, heq⟩
    · intro ⟨i, len, hlen, hik, heq⟩
      by_cases htop : i + len = m + 1
      · have hsub : m + 1 - i = len := by omega
        have hrow := (hasRowSum_iff f (m + 1) x m).mpr ⟨i, by omega, by rw [hsub]; exact heq⟩
        rw [hrow]; rfl
      · have h1 := ih.mpr ⟨i, len, hlen, by omega, heq⟩
        rw [h1]
        cases hasRowSum f (m + 1) x m <;> rfl

def findLeastValid (P : Nat → Bool) (cur : Nat) : Nat → Nat
  | 0 => cur
  | fuel + 1 => if P cur then findLeastValid P (cur + 1) fuel else cur

private theorem findLeastValid_ge (P : Nat → Bool) :
    ∀ fuel cur, cur ≤ findLeastValid P cur fuel
  | 0, _ => Nat.le_refl _
  | fuel + 1, cur => by
    dsimp [findLeastValid]
    cases hp : P cur with
    | false => simp
    | true =>
      have ih := findLeastValid_ge P fuel (cur + 1)
      simp
      omega

private theorem findLeastValid_false (P : Nat → Bool) :
    ∀ fuel cur, P (cur + fuel) = false → P (findLeastValid P cur fuel) = false
  | 0, cur, h => by simpa [findLeastValid] using h
  | fuel + 1, cur, h => by
    dsimp [findLeastValid]
    cases hp : P cur with
    | false => exact hp
    | true =>
      apply findLeastValid_false P fuel (cur + 1)
      have hassoc : cur + 1 + fuel = cur + (fuel + 1) := by omega
      rw [hassoc]; exact h

private theorem findLeastValid_min (P : Nat → Bool) :
    ∀ fuel cur x, cur ≤ x → x < findLeastValid P cur fuel → P x = true
  | 0, _, _, h1, h2 => by dsimp [findLeastValid] at h2; omega
  | fuel + 1, cur, x, h1, h2 => by
    dsimp [findLeastValid] at h2
    cases hp : P cur with
    | false => rw [hp] at h2; simp at h2; omega
    | true =>
      rw [hp] at h2
      simp at h2
      by_cases hcx : x = cur
      · subst hcx; exact hp
      · exact findLeastValid_min P fuel (cur + 1) x (by omega) h2

theorem rangeSum_split (f : Nat → Nat) (i a : Nat) :
    ∀ b, rangeSum f i (a + b) = rangeSum f i a + rangeSum f (i + a) b
  | 0 => by simp [rangeSum]
  | b + 1 => by
    have hassoc : a + (b + 1) = (a + b) + 1 := by omega
    have hidx : i + (a + b) = (i + a) + b := by omega
    rw [hassoc]
    dsimp [rangeSum]
    rw [rangeSum_split f i a b, hidx]
    omega

private theorem rangeSum_mono_len (f : Nat → Nat) (i a : Nat) :
    ∀ b, a ≤ b → rangeSum f i a ≤ rangeSum f i b
  | 0, hab => by
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl _
  | b + 1, hab => by
    by_cases h : a = b + 1
    · subst h; exact Nat.le_refl _
    · have ih := rangeSum_mono_len f i a b (by omega)
      dsimp [rangeSum]; omega

private theorem isForbiddenPrefix_upper_false (f : Nat → Nat) (k : Nat) :
    isForbiddenPrefix f (rangeSum f 0 k + 1) k = false := by
  cases hb : isForbiddenPrefix f (rangeSum f 0 k + 1) k with
  | false => rfl
  | true =>
    let ⟨i, len, _, hik, hsum⟩ := (isForbiddenPrefix_iff f (rangeSum f 0 k + 1) k).mp hb
    have hsp := rangeSum_split f 0 i len
    have h0i : 0 + i = i := by omega
    rw [h0i] at hsp
    have hmo := rangeSum_mono_len f 0 (i + len) k hik
    omega

def nextMacMahonVal (prev : Nat → Nat) (m : Nat) : Nat :=
  let start := prev m + 1
  let upper := rangeSum prev 0 (m + 1) + 1
  findLeastValid (fun x => isForbiddenPrefix prev x (m + 1)) start (upper - start)

def macmahonStage : Nat → (Nat → Nat)
  | 0 => fun _ => 1
  | m + 1 =>
    let prev := macmahonStage m
    let v := nextMacMahonVal prev m
    fun j => if j = m + 1 then v else prev j

def macmahonCanonical (k : Nat) : Nat :=
  macmahonStage k k

private theorem macmahonStage_eq_prev {m j : Nat} (hj : j ≤ m) :
    macmahonStage (m + 1) j = macmahonStage m j := by
  dsimp [macmahonStage]
  have hneq : j ≠ m + 1 := by omega
  simp [hneq]

private theorem macmahonStage_agrees :
    ∀ n j, j ≤ n → macmahonStage n j = macmahonCanonical j
  | 0, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | m + 1, j, hj => by
    by_cases hjm : j = m + 1
    · subst hjm; rfl
    · rw [macmahonStage_eq_prev (by omega)]
      exact macmahonStage_agrees m j (by omega)

private theorem isForbiddenPrefix_congr {f g : Nat → Nat} {k : Nat}
    (hfg : ∀ j < k, f j = g j) (x : Nat) :
    isForbiddenPrefix f x k = isForbiddenPrefix g x k := by
  cases hb : isForbiddenPrefix f x k with
  | true =>
    let ⟨i, len, hlen, hik, hsum⟩ := (isForbiddenPrefix_iff f x k).mp hb
    have hc := rangeSum_congr i len (fun t ht => hfg (i + t) (by omega))
    exact ((isForbiddenPrefix_iff g x k).mpr ⟨i, len, hlen, hik, by rw [← hc]; exact hsum⟩).symm
  | false =>
    cases hb2 : isForbiddenPrefix g x k with
    | false => rfl
    | true =>
      let ⟨i, len, hlen, hik, hsum⟩ := (isForbiddenPrefix_iff g x k).mp hb2
      have hc := rangeSum_congr i len (fun t ht => hfg (i + t) (by omega))
      have ht := (isForbiddenPrefix_iff f x k).mpr ⟨i, len, hlen, hik, by rw [hc]; exact hsum⟩
      rw [hb] at ht; cases ht

private theorem canonical_step_eq (m : Nat) :
    macmahonCanonical (m + 1) = nextMacMahonVal macmahonCanonical m := by
  change (if m + 1 = m + 1 then nextMacMahonVal (macmahonStage m) m else macmahonStage m (m + 1)) = _
  simp
  dsimp [nextMacMahonVal]
  have hm : macmahonStage m m = macmahonCanonical m := macmahonStage_agrees m m (Nat.le_refl m)
  have hsum : rangeSum (macmahonStage m) 0 (m + 1) = rangeSum macmahonCanonical 0 (m + 1) :=
    rangeSum_congr 0 (m + 1) (fun t ht => macmahonStage_agrees m (0 + t) (by omega))
  have hfun : (fun x => isForbiddenPrefix (macmahonStage m) x (m + 1)) =
      (fun x => isForbiddenPrefix macmahonCanonical x (m + 1)) := by
    funext x
    exact isForbiddenPrefix_congr (fun j hj => macmahonStage_agrees m j (by omega)) x
  rw [hm, hsum, hfun]

private theorem canonical_step_mono : ∀ m, macmahonCanonical m < macmahonCanonical (m + 1) := by
  intro m
  rw [canonical_step_eq m]
  dsimp [nextMacMahonVal]
  have hle := findLeastValid_ge (fun x => isForbiddenPrefix macmahonCanonical x (m + 1))
    (rangeSum macmahonCanonical 0 (m + 1) + 1 - (macmahonCanonical m + 1))
    (macmahonCanonical m + 1)
  omega

/-- Theorem 4: Unconditional constructive proof that `macmahonCanonical` satisfies `IsMacMahon`. -/
theorem isMacMahon_canonical : IsMacMahon macmahonCanonical := by
  have hmono : ∀ i j, i < j → macmahonCanonical i < macmahonCanonical j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ m ih =>
      have hstep := canonical_step_mono m
      by_cases him : i = m
      · subst him; exact hstep
      · have h1 := ih (by omega)
        omega
  refine ⟨rfl, hmono, ?_, ?_⟩
  · intro k i len hlen hsum
    have hik : i + len ≤ k := by
      by_cases hle : i + len ≤ k
      · exact hle
      · cases len with
        | zero => omega
        | succ t =>
          cases t with
          | zero => omega
          | succ u =>
            have hstep : rangeSum macmahonCanonical i (u + 2) =
                rangeSum macmahonCanonical i (u + 1) + macmahonCanonical (i + (u + 1)) := rfl
            rw [hstep] at hsum
            have hl1 := rangeSum_ge_last macmahonCanonical i (u + 1) (by omega)
            have hi1 : 1 ≤ macmahonCanonical (i + (u + 1) - 1) := by
              have := strictMono_ge_succ_pos (A := macmahonCanonical) (Nat.le_refl 1)
                hmono (i + (u + 1) - 1)
              omega
            have hAk : macmahonCanonical k ≤ macmahonCanonical (i + (u + 1)) :=
              strictMono_le hmono (by omega)
            omega
    cases k with
    | zero => omega
    | succ m =>
      have hforb : isForbiddenPrefix macmahonCanonical (macmahonCanonical (m + 1)) (m + 1) = true :=
        (isForbiddenPrefix_iff macmahonCanonical (macmahonCanonical (m + 1)) (m + 1)).mpr
          ⟨i, len, hlen, hik, hsum⟩
      have hlast_le : macmahonCanonical m ≤ rangeSum macmahonCanonical 0 (m + 1) := by
        have hl := rangeSum_ge_last macmahonCanonical 0 (m + 1) (by omega)
        have heq : 0 + (m + 1) - 1 = m := by omega
        rw [heq] at hl; exact hl
      let start := macmahonCanonical m + 1
      let upper := rangeSum macmahonCanonical 0 (m + 1) + 1
      have hfuel : start + (upper - start) = upper := by omega
      have hup_false :
          (fun x => isForbiddenPrefix macmahonCanonical x (m + 1)) (start + (upper - start)) = false := by
        dsimp
        rw [hfuel]
        exact isForbiddenPrefix_upper_false macmahonCanonical (m + 1)
      have hnforb : isForbiddenPrefix macmahonCanonical (macmahonCanonical (m + 1)) (m + 1) = false := by
        rw [canonical_step_eq m]
        exact findLeastValid_false
          (fun x => isForbiddenPrefix macmahonCanonical x (m + 1)) (upper - start) start hup_false
      rw [hnforb] at hforb
      cases hforb
  · intro k x hx1 hprev hxk
    cases k with
    | zero =>
      change x < 1 at hxk
      omega
    | succ m =>
      have hxm : macmahonCanonical m < x := hprev m (by omega)
      have hxk' : x < nextMacMahonVal macmahonCanonical m := by
        rw [← canonical_step_eq m]; exact hxk
      have hforb : isForbiddenPrefix macmahonCanonical x (m + 1) = true :=
        findLeastValid_min _ _ (macmahonCanonical m + 1) x (by omega) hxk'
      exact (isForbiddenPrefix_iff macmahonCanonical x (m + 1)).mp hforb

/-! ### Section 2: `m6` Theorem 1 — Constructive Refutation of Periodic CSF Sequences -/

theorem rangeSum_succ_left (A : Nat → Nat) (i : Nat) :
    ∀ len, rangeSum A i (len + 1) = A i + rangeSum A (i + 1) len
  | 0 => by dsimp [rangeSum]; omega
  | len + 1 => by
    have ih := rangeSum_succ_left A i len
    have hidx : i + (len + 1) = (i + 1) + len := by omega
    change rangeSum A i (len + 1) + A (i + (len + 1)) =
      A i + (rangeSum A (i + 1) len + A ((i + 1) + len))
    rw [hidx, ih]
    omega

private theorem mul_left_comm_nat (a b c : Nat) : a * (b * c) = b * (a * c) := by
  calc
    a * (b * c) = (a * b) * c := (Nat.mul_assoc a b c).symm
    _ = (b * a) * c := by rw [Nat.mul_comm a b]
    _ = b * (a * c) := Nat.mul_assoc b a c

private theorem periodic_shift {A : Nat → Nat} {p M : Nat}
    (hper : ∀ k, A (k + p) = A k + M) : ∀ r k, A (k + r * p) = A k + r * M
  | 0, k => by simp
  | r + 1, k => by
    have h1 : k + (r + 1) * p = (k + r * p) + p := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (r + 1) * M = r * M + M := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [h1, hper (k + r * p), periodic_shift hper r k, h2]
    omega

private theorem periodic_block_sum {A : Nat → Nat} {p M : Nat}
    (hper : ∀ k, A (k + p) = A k + M) (r i : Nat) :
    ∀ len, rangeSum A (i + r * p) len = rangeSum A i len + len * (r * M)
  | 0 => by simp [rangeSum]
  | len + 1 => by
    dsimp [rangeSum]
    have ih := periodic_block_sum hper r i len
    have hidx : i + r * p + len = (i + len) + r * p := by omega
    rw [ih, hidx, periodic_shift hper r (i + len)]
    have hmul : (len + 1) * (r * M) = len * (r * M) + r * M := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem odd_sq_step (t : Nat) :
    (t + 2) * (2 * t + 3) = (t + 1) * (2 * t + 1) + (2 * t + 2) + (2 * t + 3) := by
  have h1 : (t + 2) * (2 * t + 3) = (t + 1) * (2 * t + 3) + (2 * t + 3) := by
    have : t + 2 = (t + 1) + 1 := by omega
    rw [this, Nat.add_mul, Nat.one_mul]
  have h2 : (t + 1) * (2 * t + 3) = (t + 1) * (2 * t + 1) + (t + 1) * 2 := by
    have : 2 * t + 3 = (2 * t + 1) + 2 := by omega
    rw [this, Nat.mul_add]
  omega

private theorem periodic_even_blocks {A : Nat → Nat} {p M : Nat}
    (hper : ∀ k, A (k + p) = A k + M) :
    ∀ m, rangeSum A 1 (2 * m * p) = m * (2 * rangeSum A 1 p + (2 * m - 1) * (p * M))
  | 0 => by simp [rangeSum]
  | m + 1 => by
    have hlen : 2 * (m + 1) * p = 2 * m * p + (p + p) := by
      have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
      have h2p : 2 * p = p + p := Nat.two_mul p
      rw [h2m, Nat.add_mul, h2p]
    rw [hlen, rangeSum_split A 1 (2 * m * p) (p + p),
        rangeSum_split A (1 + 2 * m * p) p p]
    have hidx2 : 1 + 2 * m * p + p = 1 + (2 * m + 1) * p := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hidx2, periodic_even_blocks hper m,
        periodic_block_sum hper (2 * m) 1 p,
        periodic_block_sum hper (2 * m + 1) 1 p]
    rw [mul_left_comm_nat p (2 * m) M, mul_left_comm_nat p (2 * m + 1) M]
    let B1 := rangeSum A 1 p
    let K := p * M
    change m * (2 * B1 + (2 * m - 1) * K) + ((B1 + 2 * m * K) + (B1 + (2 * m + 1) * K)) =
      (m + 1) * (2 * B1 + (2 * (m + 1) - 1) * K)
    cases m with
    | zero =>
      simp
      omega
    | succ t =>
      have hsub1 : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
      have hsub2 : 2 * (t + 1 + 1) - 1 = 2 * t + 3 := by omega
      have h2m1 : 2 * (t + 1) + 1 = 2 * t + 3 := by omega
      have h2m : 2 * (t + 1) = 2 * t + 2 := by omega
      have ht2 : t + 1 + 1 = t + 2 := by omega
      rw [hsub1, hsub2, h2m1, h2m, ht2]
      rw [Nat.mul_add (t + 1), Nat.mul_add (t + 2),
          ← Nat.mul_assoc (t + 1) (2 * t + 1) K,
          ← Nat.mul_assoc (t + 2) (2 * t + 3) K,
          odd_sq_step t]
      have hB : (t + 2) * (2 * B1) = (t + 1) * (2 * B1) + B1 + B1 := by
        have : t + 2 = (t + 1) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
        omega
      have hK : ((t + 1) * (2 * t + 1) + (2 * t + 2) + (2 * t + 3)) * K =
          (t + 1) * (2 * t + 1) * K + (2 * t + 2) * K + (2 * t + 3) * K := by
        rw [Nat.add_mul, Nat.add_mul]
      omega

/-- Theorem 5 (`m6` Theorem 1): No infinite CSF sequence is difference-periodic (`A(k + p) = A k + M`
    for `p >= 1, M >= 1`), proved constructively via explicit witness `len = 2 * M * p + 1`. -/
theorem no_periodic_csf {A : Nat → Nat} (hA : IsCSF A) (p M : Nat)
    (hp : 1 ≤ p) (hM : 1 ≤ M) (hper : ∀ k, A (k + p) = A k + M) : False := by
  let Q := 2 * rangeSum A 1 p + (2 * M - 1) * (p * M)
  have heven := periodic_even_blocks hper M
  have hcomm : M * Q = Q * M := Nat.mul_comm M Q
  have hsum : rangeSum A 0 (2 * M * p + 1) = A (Q * p) := by
    rw [rangeSum_succ_left A 0 (2 * M * p), heven]
    change A 0 + M * Q = A (Q * p)
    rw [hcomm]
    have hsh := periodic_shift hper Q 0
    have h0 : 0 + Q * p = Q * p := by omega
    rw [h0] at hsh
    exact hsh.symm
  have hMp : 1 ≤ M * p := by
    have := Nat.mul_le_mul hM hp
    omega
  have hlen : 2 ≤ 2 * M * p + 1 := by
    have : 2 * (M * p) = 2 * M * p := (Nat.mul_assoc 2 M p).symm
    omega
  exact hA.hvalid (Q * p) 0 (2 * M * p + 1) hlen hsum

/-! ### Section 3: 4-Adic Upper-Density Bound `d^*(A) <= 2/3` and Unconditional `3/2` Lower Bound -/

def countHits (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countHits P n + (if P (n + 1) then 1 else 0)

theorem countHits_mono (P : Nat → Bool) (a : Nat) :
    ∀ b, a ≤ b → countHits P a ≤ countHits P b
  | 0, hab => by
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl _
  | b + 1, hab => by
    by_cases h : a = b + 1
    · subst h; exact Nat.le_refl _
    · have ih := countHits_mono P a b (by omega)
      dsimp [countHits]
      split <;> omega

theorem countHits_sub_le (P : Nat → Bool) (a : Nat) :
    ∀ b, a ≤ b → countHits P b ≤ countHits P a + (b - a)
  | 0, hab => by
    have ha : a = 0 := by omega
    subst ha; omega
  | b + 1, hab => by
    by_cases h : a = b + 1
    · subst h; omega
    · have ih := countHits_sub_le P a b (by omega)
      dsimp [countHits]
      split <;> omega

theorem countHits_all_false (P : Nat → Bool) :
    ∀ n, (∀ y, 1 ≤ y → y ≤ n → P y = false) → countHits P n = 0
  | 0, _ => rfl
  | n + 1, h => by
    dsimp [countHits]
    have ih := countHits_all_false P n (fun y hy1 hy2 => h y hy1 (by omega))
    have hlast := h (n + 1) (by omega) (by omega)
    simp [ih, hlast]

theorem countHits_all_true (P : Nat → Bool) :
    ∀ n, (∀ y, 1 ≤ y → y ≤ n → P y = true) → countHits P n = n
  | 0, _ => rfl
  | n + 1, h => by
    dsimp [countHits]
    have ih := countHits_all_true P n (fun y hy1 hy2 => h y hy1 (by omega))
    have hlast := h (n + 1) (by omega) (by omega)
    simp [ih, hlast]

theorem countHits_congr (P Q : Nat → Bool) :
    ∀ n, (∀ y, 1 ≤ y → y ≤ n → P y = Q y) → countHits P n = countHits Q n
  | 0, _ => rfl
  | n + 1, h => by
    dsimp [countHits]
    have ih := countHits_congr P Q n (fun y hy1 hy2 => h y hy1 (by omega))
    have hlast := h (n + 1) (by omega) (by omega)
    simp [ih, hlast]

theorem countHits_split_threshold (P : Nat → Bool) (H : Nat) :
    ∀ y, H ≤ y → countHits P y = countHits P H + countHits (fun z => P z && decide (H < z)) y
  | 0, hH0 => by
    have h0 : H = 0 := by omega
    subst h0; rfl
  | m + 1, hHm => by
    by_cases heq : H = m + 1
    · rw [← heq]
      have hz : countHits (fun z => P z && decide (H < z)) H = 0 := by
        apply countHits_all_false
        intro z _ hzH
        have hd : decide (H < z) = false := decide_eq_false (by omega)
        rw [hd]
        cases P z <;> rfl
      rw [hz]; omega
    · have ih := countHits_split_threshold P H m (by omega)
      have hd : decide (H < m + 1) = true := decide_eq_true (by omega)
      have hstep : countHits (fun z => P z && decide (H < z)) (m + 1) =
          countHits (fun z => P z && decide (H < z)) m + (if P (m + 1) then 1 else 0) := by
        dsimp [countHits]
        simp [hd]
      rw [hstep]
      dsimp [countHits]
      rw [ih]
      omega

theorem countHits_disjoint_after (P Q : Nat → Bool) (H : Nat)
    (hPH : ∀ z, 1 ≤ z → z ≤ H → P z = false)
    (hQH : ∀ z, 1 ≤ z → z ≤ H → Q z = false) :
    ∀ y, H ≤ y → (∀ z, H < z → z ≤ y → ¬(P z = true ∧ Q z = true)) →
      countHits P y + countHits Q y ≤ y - H
  | 0, hH0, _ => by
    have h0 : H = 0 := by omega
    subst h0
    dsimp [countHits]; omega
  | m + 1, hHm, hdisj => by
    by_cases heq : H = m + 1
    · rw [← heq]
      have hp0 := countHits_all_false P H hPH
      have hq0 := countHits_all_false Q H hQH
      rw [hp0, hq0]; omega
    · have ih := countHits_disjoint_after P Q H hPH hQH m (by omega)
        (fun z hz1 hz2 => hdisj z hz1 (by omega))
      have htop := hdisj (m + 1) (by omega) (by omega)
      dsimp [countHits]
      cases hp : P (m + 1) <;> cases hq : Q (m + 1)
      · simp; omega
      · simp; omega
      · simp; omega
      · exact False.elim (htop ⟨hp, hq⟩)

theorem countHits_strictMono_ge (P : Nat → Bool) (f : Nat → Nat)
    (hf : ∀ i j, i < j → f i < f j) :
    ∀ M N, (∀ j < M, 1 ≤ f j ∧ f j ≤ N ∧ P (f j) = true) → M ≤ countHits P N
  | 0, _, _ => Nat.zero_le _
  | M + 1, N, hMN => by
    have ⟨hf1, hfN, hfp⟩ := hMN M (by omega)
    let u := f M - 1
    have hu : u + 1 = f M := by omega
    have ih := countHits_strictMono_ge P f hf M u (by
      intro j hj
      have ⟨h1, _, hp⟩ := hMN j (by omega)
      have hlt := hf j M hj
      exact ⟨h1, by omega, hp⟩)
    have hstep : countHits P (u + 1) = countHits P u + 1 := by
      dsimp [countHits]
      rw [hu]
      simp [hfp]
    have hmono := countHits_mono P (u + 1) N (by omega)
    omega

def memNat : List Nat → Nat → Bool
  | [], _ => false
  | v :: tl, y => decide (v = y) || memNat tl y

theorem memNat_append (L1 L2 : List Nat) (y : Nat) :
    memNat (L1 ++ L2) y = (memNat L1 y || memNat L2 y) := by
  induction L1 with
  | nil => rfl
  | cons v tl ih =>
    dsimp [memNat]
    rw [ih]
    cases decide (v = y) <;> cases memNat tl y <;> cases memNat L2 y <;> rfl

theorem countHits_or_eq_succ (P : Nat → Bool) (v : Nat) :
    ∀ N, countHits (fun y => decide (v = y) || P y) N ≤ countHits P N + 1
  | 0 => by dsimp [countHits]; omega
  | m + 1 => by
    by_cases hv : v = m + 1
    · have hcong : countHits (fun y => decide (v = y) || P y) m = countHits P m := by
        apply countHits_congr
        intro y _ hym
        have hneq : decide (v = y) = false := decide_eq_false (by omega)
        rw [hneq]; rfl
      dsimp [countHits]
      rw [hcong]
      split <;> split <;> omega
    · have ih := countHits_or_eq_succ P v m
      have hneq : decide (v = m + 1) = false := decide_eq_false hv
      dsimp [countHits]
      simp [hneq]
      split <;> omega

theorem countHits_memNat_le : ∀ (L : List Nat) (N : Nat), countHits (memNat L) N ≤ L.length
  | [], N => by
    have hz : countHits (memNat []) N = 0 := countHits_all_false (memNat []) N (fun _ _ _ => rfl)
    rw [hz]; exact Nat.zero_le _
  | v :: tl, N => by
    dsimp [memNat, List.length]
    have h1 := countHits_or_eq_succ (memNat tl) v N
    have h2 := countHits_memNat_le tl N
    omega

theorem countHits_le_of_imp (P Q : Nat → Bool) :
    ∀ n, (∀ y, 1 ≤ y → y ≤ n → P y = true → Q y = true) → countHits P n ≤ countHits Q n
  | 0, _ => Nat.le_refl 0
  | n + 1, himp => by
    dsimp [countHits]
    have ih := countHits_le_of_imp P Q n (fun y hy1 hy2 => himp y hy1 (by omega))
    cases hp : P (n + 1) with
    | false =>
      simp
      split <;> omega
    | true =>
      have hq := himp (n + 1) (by omega) (by omega) hp
      simp [hq]
      omega

def inPrefix (A : Nat → Nat) : Nat → Nat → Bool
  | 0, _ => false
  | m + 1, y => inPrefix A m y || decide (A m = y)

theorem inPrefix_iff (A : Nat → Nat) (n y : Nat) :
    inPrefix A n y = true ↔ ∃ j < n, A j = y := by
  induction n with
  | zero =>
    dsimp [inPrefix]
    constructor
    · intro h; cases h
    · intro ⟨_, hj, _⟩; omega
  | succ m ih =>
    dsimp [inPrefix]
    constructor
    · intro h
      cases h1 : inPrefix A m y with
      | true =>
        let ⟨j, hj, heq⟩ := ih.mp h1
        exact ⟨j, by omega, heq⟩
      | false =>
        rw [h1] at h
        have heq : A m = y := of_decide_eq_true h
        exact ⟨m, by omega, heq⟩
    · intro ⟨j, hj, heq⟩
      by_cases hjm : j < m
      · have h1 := ih.mpr ⟨j, hjm, heq⟩
        rw [h1]; rfl
      · have hjeq : j = m := by omega
        subst hjeq
        have hd : decide (A j = y) = true := decide_eq_true heq
        rw [hd]
        cases inPrefix A j y <;> rfl

/-- Exact counting function `A(y) = |{j : A j <= y}|` for any sequence `A` with `A j >= j + 1`. -/
def countSeq (A : Nat → Nat) (y : Nat) : Nat :=
  countHits (inPrefix A y) y

private theorem inPrefix_csf_iff {A : Nat → Nat} (hA : IsCSF A) {n z : Nat} (hzn : z ≤ n) :
    inPrefix A n z = true ↔ ∃ j, A j = z := by
  rw [inPrefix_iff]
  constructor
  · intro ⟨j, _, hj⟩; exact ⟨j, hj⟩
  · intro ⟨j, hj⟩
    have hge := strictMono_ge_succ_pos hA.hpos hA.hmono j
    exact ⟨j, by omega, hj⟩

private theorem inPrefix_csf_congr {A : Nat → Nat} (hA : IsCSF A) {n1 n2 z : Nat}
    (hz1 : z ≤ n1) (hz2 : z ≤ n2) :
    inPrefix A n1 z = inPrefix A n2 z := by
  cases h1 : inPrefix A n1 z with
  | true =>
    have hex := (inPrefix_csf_iff hA hz1).mp h1
    exact ((inPrefix_csf_iff hA hz2).mpr hex).symm
  | false =>
    cases h2 : inPrefix A n2 z with
    | false => rfl
    | true =>
      have hex := (inPrefix_csf_iff hA hz2).mp h2
      have ht := (inPrefix_csf_iff hA hz1).mpr hex
      rw [h1] at ht; cases ht

private theorem splitAtThreshold {A : Nat → Nat} (hmono : ∀ i j, i < j → A i < A j) (H : Nat) :
    ∀ n, ∃ r ≤ n, (∀ j < r, A j ≤ H) ∧ (∀ j, r ≤ j → j < n → H < A j)
  | 0 => ⟨0, Nat.le_refl 0, fun _ hj => by omega, fun _ _ hj => by omega⟩
  | m + 1 => by
    let ⟨r, hrm, hle, hgt⟩ := splitAtThreshold hmono H m
    by_cases hcond : r = m ∧ A m ≤ H
    · refine ⟨m + 1, Nat.le_refl _, ?_, fun _ _ hj => by omega⟩
      intro j hj
      by_cases hjm : j < m
      · exact hle j (by omega)
      · have hjeq : j = m := by omega
        subst hjeq
        exact hcond.2
    · have hAm : H < A m := by
        by_cases hrm_eq : r = m
        · omega
        · have hr_lt : r < m := by omega
          have h1 := hgt r (Nat.le_refl r) hr_lt
          have h2 := hmono r m hr_lt
          omega
      refine ⟨r, by omega, hle, ?_⟩
      intro j hrj hj
      by_cases hjm : j < m
      · exact hgt j hrj hjm
      · have hjeq : j = m := by omega
        subst hjeq
        exact hAm

def subseqList (A : Nat → Nat) (start : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => A (start + m) :: subseqList A start m

theorem subseqList_length (A : Nat → Nat) (start : Nat) :
    ∀ m, (subseqList A start m).length = m
  | 0 => rfl
  | m + 1 => by dsimp [subseqList]; rw [subseqList_length A start m]

theorem memNat_subseqList (A : Nat → Nat) (start : Nat) :
    ∀ m t, t < m → memNat (subseqList A start m) (A (start + t)) = true
  | 0, _, ht => by omega
  | m + 1, t, ht => by
    dsimp [subseqList, memNat]
    by_cases htm : t = m
    · subst htm
      have hd : decide (A (start + t) = A (start + t)) = true := decide_eq_true rfl
      rw [hd]; rfl
    · have ih := memNat_subseqList A start m t (by omega)
      rw [ih]
      cases decide (A (start + m) = A (start + t)) <;> rfl

def inAdjSumsShift (A : Nat → Nat) (start : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | m + 1, z => inAdjSumsShift A start m z || decide (A (start + m) + A (start + m + 1) = z)

theorem inAdjSumsShift_iff (A : Nat → Nat) (start m z : Nat) :
    inAdjSumsShift A start m z = true ↔ ∃ t < m, A (start + t) + A (start + t + 1) = z := by
  induction m with
  | zero =>
    dsimp [inAdjSumsShift]
    constructor
    · intro h; cases h
    · intro ⟨_, ht, _⟩; omega
  | succ m ih =>
    dsimp [inAdjSumsShift]
    constructor
    · intro h
      cases h1 : inAdjSumsShift A start m z with
      | true =>
        let ⟨t, ht, heq⟩ := ih.mp h1
        exact ⟨t, by omega, heq⟩
      | false =>
        rw [h1] at h
        exact ⟨m, by omega, of_decide_eq_true h⟩
    · intro ⟨t, ht, heq⟩
      by_cases htm : t < m
      · rw [ih.mpr ⟨t, htm, heq⟩]; rfl
      · have hteq : t = m := by omega
        subst hteq
        have hd : decide (A (start + t) + A (start + t + 1) = z) = true := decide_eq_true heq
        rw [hd]
        cases inAdjSumsShift A start t z <;> rfl

/-- Theorem 6a: Universal 4-adic shell recurrence for every infinite CSF sequence `A`:
    `countSeq A y <= countSeq A (y / 4) + (y - y / 2) + 1`. -/
theorem csf_countSeq_step {A : Nat → Nat} (hA : IsCSF A) (y : Nat) :
    countSeq A y ≤ countSeq A (y / 4) + (y - y / 2) + 1 := by
  have h12 : y / 4 ≤ y / 2 := by omega
  have h2y : y / 2 ≤ y := by omega
  have hsp1 := countHits_split_threshold (inPrefix A y) (y / 2) y h2y
  have hsp2 := countHits_split_threshold (inPrefix A y) (y / 4) (y / 2) h12
  have hPH1 : countHits (inPrefix A y) (y / 4) = countSeq A (y / 4) := by
    apply countHits_congr
    intro z _ hz1
    exact inPrefix_csf_congr hA (by omega) hz1
  have htot : countSeq A y = countSeq A (y / 4) +
      countHits (fun z => inPrefix A y z && decide (y / 4 < z)) (y / 2) +
      countHits (fun z => inPrefix A y z && decide (y / 2 < z)) y := by
    change countHits (inPrefix A y) y = _
    rw [hsp1, hsp2, hPH1]
  let ⟨r1, hr1y, hle1, hgt1⟩ := splitAtThreshold hA.hmono (y / 4) y
  let ⟨r2, hr2y, hle2, hgt2⟩ := splitAtThreshold hA.hmono (y / 2) y
  have hr12 : r1 ≤ r2 := by
    by_cases h : r1 ≤ r2
    · exact h
    · have hlt : r2 < r1 := by omega
      have ha1 : A r2 ≤ y / 4 := hle1 r2 hlt
      have ha2 : y / 2 < A r2 := hgt2 r2 (Nat.le_refl r2) (by omega)
      omega
  have hmid_le : countHits (fun z => inPrefix A y z && decide (y / 4 < z)) (y / 2) ≤ r2 - r1 := by
    have himp : countHits (fun z => inPrefix A y z && decide (y / 4 < z)) (y / 2) ≤
        countHits (memNat (subseqList A r1 (r2 - r1))) (y / 2) := by
      apply countHits_le_of_imp
      intro z _ hz2 hp
      cases hpz : inPrefix A y z with
      | false => rw [hpz] at hp; cases hp
      | true =>
        rw [hpz] at hp
        have hz1 : y / 4 < z := of_decide_eq_true hp
        let ⟨j, hjy, hAj⟩ := (inPrefix_iff A y z).mp hpz
        have hj_ge : r1 ≤ j := by
          by_cases h : r1 ≤ j
          · exact h
          · have := hle1 j (by omega)
            omega
        have hj_lt : j < r2 := by
          by_cases h : j < r2
          · exact h
          · have := hgt2 j (by omega) hjy
            omega
        have hidx : r1 + (j - r1) = j := by omega
        have hmem := memNat_subseqList A r1 (r2 - r1) (j - r1) (by omega)
        rw [hidx, hAj] at hmem
        exact hmem
    have hlen := countHits_memNat_le (subseqList A r1 (r2 - r1)) (y / 2)
    rw [subseqList_length] at hlen
    omega
  by_cases hsmall : r2 - r1 ≤ 1
  · have hhi_zero : countHits (fun z => inPrefix A y z && decide (y / 2 < z)) (y / 2) = 0 := by
      apply countHits_all_false
      intro z _ hz2
      have hd : decide (y / 2 < z) = false := decide_eq_false (by omega)
      rw [hd]
      cases inPrefix A y z <;> rfl
    have hhi_le := countHits_sub_le (fun z => inPrefix A y z && decide (y / 2 < z)) (y / 2) y h2y
    rw [hhi_zero] at hhi_le
    rw [htot]
    omega
  · have hm1 : 1 ≤ r2 - r1 - 1 := by omega
    have hPH2 : ∀ z, 1 ≤ z → z ≤ y / 2 →
        (inPrefix A y z && decide (y / 2 < z)) = false := by
      intro z _ hz2
      have hd : decide (y / 2 < z) = false := decide_eq_false (by omega)
      rw [hd]
      cases inPrefix A y z <;> rfl
    have hQH2 : ∀ z, 1 ≤ z → z ≤ y / 2 →
        (inAdjSumsShift A r1 (r2 - r1 - 1) z && decide (y / 2 < z)) = false := by
      intro z _ hz2
      have hd : decide (y / 2 < z) = false := decide_eq_false (by omega)
      rw [hd]
      cases inAdjSumsShift A r1 (r2 - r1 - 1) z <;> rfl
    have hdisj : ∀ z, y / 2 < z → z ≤ y →
        ¬((inPrefix A y z && decide (y / 2 < z)) = true ∧
          (inAdjSumsShift A r1 (r2 - r1 - 1) z && decide (y / 2 < z)) = true) := by
      intro z _ _ ⟨hp, hq⟩
      have hd : decide (y / 2 < z) = true := decide_eq_true (by omega)
      rw [hd] at hp hq
      simp at hp hq
      let ⟨k, _, hk⟩ := (inPrefix_iff A y z).mp hp
      let ⟨t, _, ht⟩ := (inAdjSumsShift_iff A r1 (r2 - r1 - 1) z).mp hq
      have hrs : rangeSum A (r1 + t) 2 = z := by
        dsimp [rangeSum]
        omega
      rw [← hk] at hrs
      exact hA.hvalid k (r1 + t) 2 (by omega) hrs
    have hpack := countHits_disjoint_after
      (fun z => inPrefix A y z && decide (y / 2 < z))
      (fun z => inAdjSumsShift A r1 (r2 - r1 - 1) z && decide (y / 2 < z))
      (y / 2) hPH2 hQH2 y h2y hdisj
    have hQ_lb : r2 - r1 - 1 ≤
        countHits (fun z => inAdjSumsShift A r1 (r2 - r1 - 1) z && decide (y / 2 < z)) y := by
      apply countHits_strictMono_ge
        (fun z => inAdjSumsShift A r1 (r2 - r1 - 1) z && decide (y / 2 < z))
        (fun t => A (r1 + t) + A (r1 + t + 1))
      · intro i j hij
        have h1 := hA.hmono (r1 + i) (r1 + j) (by omega)
        have h2 := hA.hmono (r1 + i + 1) (r1 + j + 1) (by omega)
        omega
      · intro t ht
        have ha_gt : y / 4 < A (r1 + t) := hgt1 (r1 + t) (by omega) (by omega)
        have hb_lt : A (r1 + t) < A (r1 + t + 1) := hA.hmono (r1 + t) (r1 + t + 1) (by omega)
        have hb_le : A (r1 + t + 1) ≤ y / 2 := hle2 (r1 + t + 1) (by omega)
        have hsum_gt : y / 2 < A (r1 + t) + A (r1 + t + 1) := by omega
        have hsum_le : A (r1 + t) + A (r1 + t + 1) ≤ y := by omega
        have hin : inAdjSumsShift A r1 (r2 - r1 - 1) (A (r1 + t) + A (r1 + t + 1)) = true :=
          (inAdjSumsShift_iff A r1 (r2 - r1 - 1) _).mpr ⟨t, ht, rfl⟩
        have hd : decide (y / 2 < A (r1 + t) + A (r1 + t + 1)) = true := decide_eq_true hsum_gt
        refine ⟨by omega, hsum_le, ?_⟩
        rw [hin, hd]; rfl
    rw [htot]
    omega

/-- Base-4 logarithmic depth `ceil(log_4(y + 1))`. -/
def div4Depth (y : Nat) : Nat :=
  if y = 0 then 0 else 1 + div4Depth (y / 4)
termination_by y
decreasing_by omega

theorem div4Depth_zero : div4Depth 0 = 0 := by
  unfold div4Depth; rfl

theorem div4Depth_pos {y : Nat} (hy : 0 < y) : div4Depth y = 1 + div4Depth (y / 4) := by
  rw [div4Depth]
  have hne : ¬(y = 0) := by omega
  simp [hne]

/-- Theorem 6b (Repairs `m6` Theorem 2 silent weakening):
    For EVERY infinite CSF sequence `A` and EVERY `y : Nat`,
    `3 * countSeq A y <= 2 * y + 4 * div4Depth y` (proving upper asymptotic density `d^*(A) <= 2/3`). -/
theorem csf_countSeq_four_adic_upper {A : Nat → Nat} (hA : IsCSF A) (y : Nat) :
    3 * countSeq A y ≤ 2 * y + 4 * div4Depth y := by
  by_cases hy0 : y = 0
  · subst hy0
    dsimp [countSeq, countHits]
    rw [div4Depth_zero]; omega
  · have hypos : 0 < y := by omega
    have ih := csf_countSeq_four_adic_upper hA (y / 4)
    have hstep := csf_countSeq_step hA y
    rw [div4Depth_pos hypos]
    omega
termination_by y
decreasing_by omega

/-- Theorem 6c: Unconditional `3/2`-slope lower bound for every infinite CSF sequence `A`
    (`3 * (k + 1) <= 2 * A k + 4 * div4Depth (A k)`). -/
theorem csf_three_halves_lower {A : Nat → Nat} (hA : IsCSF A) (k : Nat) :
    3 * (k + 1) ≤ 2 * A k + 4 * div4Depth (A k) := by
  have hcnt : k + 1 ≤ countSeq A (A k) := by
    dsimp [countSeq]
    apply countHits_strictMono_ge (inPrefix A (A k)) A hA.hmono
    intro j hj
    have hj_le : A j ≤ A k := strictMono_le hA.hmono (by omega)
    have hge := strictMono_ge_succ_pos hA.hpos hA.hmono j
    exact ⟨by omega, hj_le, (inPrefix_csf_iff hA hj_le).mpr ⟨j, rfl⟩⟩
  have hub := csf_countSeq_four_adic_upper hA (A k)
  omega

/-- Theorem 6d: Unconditional `3/2`-slope lower bound for MacMahon's segmented numbers (`A002048`),
    proving `liminf_{n -> \infty} a(n)/n >= 3/2` (`3 * n <= 2 * a(n) + 4 * ceil(log_4(a(n)+1))`). -/
theorem macmahon_three_halves_lower {A : Nat → Nat} (hA : IsMacMahon A) (k : Nat) :
    3 * (k + 1) ≤ 2 * A k + 4 * div4Depth (A k) :=
  csf_three_halves_lower (isMacMahon_isCSF hA) k

/-! ### Section 4: Classical Binomial Upper Bound & OM #91 `TEORI.md` Theorem 4 -/

def prefixList (A : Nat → Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => A m :: prefixList A m

theorem prefixList_length (A : Nat → Nat) : ∀ k, (prefixList A k).length = k
  | 0 => rfl
  | m + 1 => by dsimp [prefixList]; rw [prefixList_length A m]

theorem memNat_prefixList (A : Nat → Nat) :
    ∀ k j, j < k → memNat (prefixList A k) (A j) = true
  | 0, _, hj => by omega
  | m + 1, j, hj => by
    dsimp [prefixList, memNat]
    by_cases hjm : j = m
    · subst hjm
      have hd : decide (A j = A j) = true := decide_eq_true rfl
      rw [hd]; rfl
    · have ih := memNat_prefixList A m j (by omega)
      rw [ih]
      cases decide (A m = A j) <;> rfl

def filteredRowSums (A : Nat → Nat) (dropFn : Nat → Nat → Bool) (r : Nat) : Nat → List Nat
  | 0 => []
  | c + 1 =>
    if dropFn c r then filteredRowSums A dropFn r c
    else rangeSum A c (r - c) :: filteredRowSums A dropFn r c

def filteredPairSums (A : Nat → Nat) (dropFn : Nat → Nat → Bool) : Nat → List Nat
  | 0 => []
  | m + 1 => filteredRowSums A dropFn (m + 1) m ++ filteredPairSums A dropFn m

theorem memNat_filteredRowSums (A : Nat → Nat) (dropFn : Nat → Nat → Bool) (r : Nat) :
    ∀ m c, c < m → dropFn c r = false →
      memNat (filteredRowSums A dropFn r m) (rangeSum A c (r - c)) = true
  | 0, _, hc, _ => by omega
  | m + 1, c, hc, hkeep => by
    dsimp [filteredRowSums]
    by_cases hcm : c = m
    · subst hcm
      rw [hkeep]
      dsimp [memNat]
      have hd : decide (rangeSum A c (r - c) = rangeSum A c (r - c)) = true := decide_eq_true rfl
      rw [hd]; rfl
    · have ih := memNat_filteredRowSums A dropFn r m c (by omega) hkeep
      cases dropFn m r with
      | true => exact ih
      | false =>
        dsimp [memNat]
        rw [ih]
        cases decide (rangeSum A m (r - m) = rangeSum A c (r - c)) <;> rfl

theorem memNat_filteredPairSums (A : Nat → Nat) (dropFn : Nat → Nat → Bool) :
    ∀ k c r, c + 2 ≤ r → r ≤ k → dropFn c r = false →
      memNat (filteredPairSums A dropFn k) (rangeSum A c (r - c)) = true
  | 0, _, _, _, hr, _ => by omega
  | m + 1, c, r, hcr, hr, hkeep => by
    dsimp [filteredPairSums]
    rw [memNat_append]
    by_cases hrm : r = m + 1
    · subst hrm
      have hrow := memNat_filteredRowSums A dropFn (m + 1) m c (by omega) hkeep
      rw [hrow]; rfl
    · have ih := memNat_filteredPairSums A dropFn m c r hcr (by omega) hkeep
      rw [ih]
      cases memNat (filteredRowSums A dropFn (m + 1) m) (rangeSum A c (r - c)) <;> rfl

theorem filteredRowSums_length_false (A : Nat → Nat) (r : Nat) :
    ∀ m, (filteredRowSums A (fun _ _ => false) r m).length = m
  | 0 => rfl
  | m + 1 => by
    dsimp [filteredRowSums]
    rw [filteredRowSums_length_false A r m]

private theorem succ_mul_pred_ident (m : Nat) : (m + 1) * m = m * (m - 1) + 2 * m := by
  cases m with
  | zero => rfl
  | succ t =>
    calc
      (t + 2) * (t + 1) = t * (t + 1) + 2 * (t + 1) := by rw [Nat.add_mul]
      _ = (t + 1) * t + 2 * (t + 1) := by rw [Nat.mul_comm t (t + 1)]

private theorem two_add_mul_pred_ident (k : Nat) : 2 * k + k * (k - 1) = k * (k + 1) := by
  cases k with
  | zero => rfl
  | succ m =>
    calc
      2 * (m + 1) + (m + 1) * m = (m + 1) * 2 + (m + 1) * m := by rw [Nat.mul_comm 2 (m + 1)]
      _ = (m + 1) * (2 + m) := by rw [← Nat.mul_add]
      _ = (m + 1) * (m + 2) := by rw [Nat.add_comm 2 m]

theorem two_mul_allPairSums_length (A : Nat → Nat) :
    ∀ k, 2 * (filteredPairSums A (fun _ _ => false) k).length = k * (k - 1)
  | 0 => rfl
  | m + 1 => by
    dsimp [filteredPairSums]
    rw [List.length_append, filteredRowSums_length_false]
    have ih := two_mul_allPairSums_length A m
    have hmul := succ_mul_pred_ident m
    omega

theorem macmahon_filtered_upper {A : Nat → Nat} (hA : IsMacMahon A)
    (dropFn : Nat → Nat → Bool) (k : Nat)
    (hdrop : ∀ c r, c + 2 ≤ r → r ≤ k → dropFn c r = true → A k ≤ rangeSum A c (r - c)) :
    A k ≤ (prefixList A k ++ filteredPairSums A dropFn k).length + 1 := by
  let L := prefixList A k ++ filteredPairSums A dropFn k
  have hge1 := strictMono_ge_succ_pos (by have := hA.h0; omega) hA.hmono k
  have hall : countHits (memNat L) (A k - 1) = A k - 1 := by
    apply countHits_all_true
    intro y hy1 hy2
    have hyk : y < A k := by omega
    dsimp [L]
    rw [memNat_append]
    cases macmahon_or_forbidden hA y hy1 with
    | inl hex =>
      let ⟨m, hm⟩ := hex
      have hmk : m < k := by
        by_cases hlt : m < k
        · exact hlt
        · have hAk : A k ≤ A m := strictMono_le hA.hmono (by omega)
          omega
      rw [← hm, memNat_prefixList A k m hmk]
      rfl
    | inr hforb =>
      let ⟨c, len, hlen, hck, hsum⟩ := forbidden_below_prefix hA hyk hforb
      have hkeep : dropFn c (c + len) = false := by
        cases hd : dropFn c (c + len) with
        | false => rfl
        | true =>
          have hge := hdrop c (c + len) (by omega) hck hd
          have hsub : c + len - c = len := by omega
          rw [hsub, hsum] at hge
          omega
      have hmem := memNat_filteredPairSums A dropFn k c (c + len) (by omega) hck hkeep
      have hsub : c + len - c = len := by omega
      rw [hsub, hsum] at hmem
      rw [hmem]
      cases memNat (prefixList A k) y <;> rfl
  have hle := countHits_memNat_le L (A k - 1)
  rw [hall] at hle
  dsimp [L] at hle
  omega

/-- Theorem 7: Classical quadratic upper bound `A k <= k * (k + 1) / 2 + 1`. -/
theorem macmahon_binomial_upper {A : Nat → Nat} (hA : IsMacMahon A) (k : Nat) :
    A k ≤ k * (k + 1) / 2 + 1 := by
  have hub := macmahon_filtered_upper hA (fun _ _ => false) k (fun _ _ _ _ h => by cases h)
  rw [List.length_append, prefixList_length] at hub
  have hlen := two_mul_allPairSums_length A k
  have hident := two_add_mul_pred_ident k
  omega

theorem macmahon_a1_eq_two {A : Nat → Nat} (hA : IsMacMahon A) : A 1 = 2 := by
  have h0A := hA.h0
  have hgt : 1 < A 1 := by
    have := hA.hmono 0 1 (by omega)
    omega
  by_cases hlt : 2 < A 1
  · have hprev : ∀ m < 1, A m < 2 := by
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0; omega
    let ⟨i, len, hlen, hik, _⟩ := hA.hleast 1 2 (by omega) hprev hlt
    omega
  · omega

theorem macmahon_ge_add_two {A : Nat → Nat} (hA : IsMacMahon A) {j : Nat} (hj : 2 ≤ j) :
    j + 2 ≤ A j := by
  have h0A := hA.h0
  have ha1 := macmahon_a1_eq_two hA
  have ha2_gt : 2 < A 2 := by
    have := hA.hmono 1 2 (by omega)
    omega
  have ha2_ne3 : A 2 ≠ 3 := by
    intro h3
    have hrs : rangeSum A 0 2 = A 2 := by
      dsimp [rangeSum]
      omega
    exact hA.hvalid 2 0 2 (by omega) hrs
  have ha2 : 4 ≤ A 2 := by omega
  have hsh := strictMono_add_le hA.hmono 2 (j - 2)
  have hidx : 2 + (j - 2) = j := by omega
  rw [hidx] at hsh
  omega

private theorem two_mul_rangeSum_ge_add_two {A : Nat → Nat} (hA : IsMacMahon A) :
    ∀ c len, 2 ≤ c → c * (c + 3) + 2 * rangeSum A c len ≥ (c + len) * (c + len + 3)
  | _, 0, _ => by dsimp [rangeSum]; omega
  | c, len + 1, hc2 => by
    have ih := two_mul_rangeSum_ge_add_two hA c len hc2
    have hterm := macmahon_ge_add_two hA (j := c + len) (by omega)
    have hquad : (c + (len + 1)) * (c + (len + 1) + 3) =
        (c + len) * (c + len + 3) + 2 * (c + len + 2) := by
      let u := c + len
      change (u + 1) * ((u + 3) + 1) = u * (u + 3) + 2 * (u + 2)
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
    dsimp [rangeSum]
    omega

def dropTopRow (rMax k c r : Nat) : Bool :=
  decide (c < rMax ∧ r = k)

private theorem filteredRowSums_topRow_len (A : Nat → Nat) (rMax k : Nat) :
    ∀ m, (filteredRowSums A (dropTopRow rMax k) k m).length =
      (if rMax ≤ m then m - rMax else 0)
  | 0 => by dsimp [filteredRowSums]; split <;> omega
  | m + 1 => by
    dsimp [filteredRowSums]
    have ih := filteredRowSums_topRow_len A rMax k m
    by_cases hm : m < rMax
    · have hd : dropTopRow rMax k m k = true := decide_eq_true ⟨hm, rfl⟩
      have h1 : ¬(rMax ≤ m) := by omega
      by_cases h2 : rMax ≤ m + 1
      · simp [hd, ih, h1, h2]; omega
      · simp [hd, ih, h1, h2]
    · have hd : dropTopRow rMax k m k = false := decide_eq_false (by
        intro ⟨h1, _⟩; omega)
      have h1 : rMax ≤ m := by omega
      have h2 : rMax ≤ m + 1 := by omega
      simp [hd, ih, h1, h2]
      omega

private theorem filteredRowSums_below_k_len (A : Nat → Nat) (rMax k r : Nat) (hr : r < k) :
    ∀ m, (filteredRowSums A (dropTopRow rMax k) r m).length = m
  | 0 => rfl
  | m + 1 => by
    dsimp [filteredRowSums]
    have hd : dropTopRow rMax k m r = false := decide_eq_false (by
      intro ⟨_, h2⟩; omega)
    simp [hd, filteredRowSums_below_k_len A rMax k r hr m]

private theorem quad_mono_c (a : Nat) : ∀ b, a ≤ b → a * (a + 3) ≤ b * (b + 3)
  | 0, hab => by
    have ha : a = 0 := by omega
    subst ha; omega
  | m + 1, hab => by
    by_cases h : a = m + 1
    · subst h; exact Nat.le_refl _
    · have ih := quad_mono_c a m (by omega)
      have hstep : m * (m + 3) ≤ (m + 1) * (m + 4) := by
        have hexp : (m + 1) * (m + 4) = m * (m + 3) + m + (m + 4) := by
          have : m + 4 = (m + 3) + 1 := by omega
          rw [Nat.add_mul, Nat.one_mul]
          rw [this, Nat.mul_add, Nat.mul_one]
        omega
      exact Nat.le_trans ih hstep

private theorem filteredPairSums_dropTopRow_len (A : Nat → Nat) (r k : Nat) (hr_le : r + 2 ≤ k) :
    2 * ((filteredPairSums A (dropTopRow r k) k).length + r) = k * (k - 1) := by
  cases k with
  | zero => omega
  | succ m =>
    dsimp [filteredPairSums]
    rw [List.length_append, filteredRowSums_topRow_len A r (m + 1) m]
    have hrm : r ≤ m := by omega
    simp [hrm]
    have hbelow : (filteredPairSums A (dropTopRow r (m + 1)) m).length =
        (filteredPairSums A (fun _ _ => false) m).length := by
      have hgen : ∀ s, s ≤ m →
          (filteredPairSums A (dropTopRow r (m + 1)) s).length =
          (filteredPairSums A (fun _ _ => false) s).length := by
        intro s
        induction s with
        | zero => intro _; rfl
        | succ u ih =>
          intro hu
          dsimp [filteredPairSums]
          rw [List.length_append, List.length_append,
              filteredRowSums_below_k_len A r (m + 1) (u + 1) (by omega) u,
              filteredRowSums_length_false, ih (by omega)]
      exact hgen m (Nat.le_refl m)
    rw [hbelow]
    have hlen := two_mul_allPairSums_length A m
    have hpred := succ_mul_pred_ident m
    omega

/-- Theorem 8 (OM #91 `TEORI.md` Theorem 4):
    For all `k >= 4` (1-indexed `n = k + 1 >= 5`) and all `r` satisfying
    `(2 * r + 1) * (2 * r + 1) <= 8 * (k + 1) - 15`,
    `A k + r <= k * (k + 1) / 2 + 1`. -/
theorem macmahon_teori_thm4_upper {A : Nat → Nat} (hA : IsMacMahon A)
    (k r : Nat) (hk : 4 ≤ k) (hr_cond : (2 * r + 1) * (2 * r + 1) ≤ 8 * (k + 1) - 15) :
    A k + r ≤ k * (k + 1) / 2 + 1 := by
  by_cases hr0 : r = 0
  · subst hr0
    have hb := macmahon_binomial_upper hA k
    omega
  · have hr_quad : r * (r + 1) + 2 ≤ 2 * k := by
      have hsq : (2 * r + 1) * (2 * r + 1) = 4 * (r * (r + 1)) + 1 := by
        have h1 : (2 * r + 1) * (2 * r + 1) = (2 * r) * (2 * r + 1) + (2 * r + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        have h2 : (2 * r) * (2 * r + 1) = 4 * (r * r) + 2 * r := by
          rw [Nat.mul_add, Nat.mul_one]
          have : (2 * r) * (2 * r) = 4 * (r * r) := by
            calc
              (2 * r) * (2 * r) = 2 * (r * (2 * r)) := Nat.mul_assoc 2 r (2 * r)
              _ = 2 * (2 * (r * r)) := by rw [mul_left_comm_nat r 2 r]
              _ = 4 * (r * r) := (Nat.mul_assoc 2 2 (r * r)).symm
          rw [this]
        have h3 : 4 * (r * (r + 1)) = 4 * (r * r) + 4 * r := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
        omega
      omega
    have hr_le : r + 2 ≤ k := by
      by_cases hle : r + 2 ≤ k
      · exact hle
      · have hge : k - 1 ≤ r := by omega
        have h1 : (k - 1) * k ≤ r * (r + 1) := Nat.mul_le_mul hge (by omega)
        let d := k - 4
        have hkd : k = d + 4 := by omega
        have hsub : k - 1 = d + 3 := by omega
        rw [hsub, hkd] at h1
        have hexp : (d + 3) * (d + 4) = d * d + 7 * d + 12 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        rw [hexp] at h1
        omega
    have hub := macmahon_filtered_upper hA (dropTopRow r k) k (by
      intro c r' hcr hr' hd
      have ⟨hcr_lt, hr_eq⟩ : c < r ∧ r' = k := of_decide_eq_true hd
      rw [hr_eq]
      have hbin := macmahon_binomial_upper hA k
      have hdiv2 : (k * (k + 1) / 2) * 2 ≤ k * (k + 1) :=
        Nat.div_mul_le_self (k * (k + 1)) 2
      have hkk3 : k * (k + 3) = k * (k + 1) + 2 * k := by
        have : k + 3 = (k + 1) + 2 := by omega
        rw [this, Nat.mul_add, Nat.mul_comm k 2]
      by_cases hc2 : 2 ≤ c
      · have htail := two_mul_rangeSum_ge_add_two hA c (k - c) hc2
        have hidx : c + (k - c) = k := by omega
        rw [hidx, hkk3] at htail
        cases r with
        | zero => omega
        | succ t =>
          have hcm : c * (c + 3) ≤ t * (t + 3) := quad_mono_c c t (by omega)
          have htr : (t + 1) * ((t + 1) + 1) = t * (t + 3) + 2 := by
            have h1 : (t + 1) * ((t + 1) + 1) = t * (t + 2) + 1 * (t + 2) :=
              Nat.add_mul t 1 (t + 2)
            have h2 : t * (t + 3) = t * (t + 2) + t * 1 :=
              Nat.mul_add t (t + 2) 1
            rw [Nat.one_mul] at h1
            rw [Nat.mul_one] at h2
            omega
          rw [htr] at hr_quad
          omega
      · by_cases hc0 : c = 0
        · subst hc0
          have h0 : rangeSum A 0 (k - 0) = A 0 + (A 1 + rangeSum A 2 (k - 2)) := by
            have hsub : k - 0 = (k - 2) + 1 + 1 := by omega
            rw [hsub, rangeSum_succ_left A 0 ((k - 2) + 1), rangeSum_succ_left A 1 (k - 2)]
          have htail := two_mul_rangeSum_ge_add_two hA 2 (k - 2) (Nat.le_refl 2)
          have hidx : 2 + (k - 2) = k := by omega
          rw [hidx, hkk3] at htail
          have ha0 := hA.h0
          have ha1 := macmahon_a1_eq_two hA
          omega
        · have hc1 : c = 1 := by omega
          subst hc1
          have h1 : rangeSum A 1 (k - 1) = A 1 + rangeSum A 2 (k - 2) := by
            have hsub : k - 1 = (k - 2) + 1 := by omega
            rw [hsub, rangeSum_succ_left A 1 (k - 2)]
          have htail := two_mul_rangeSum_ge_add_two hA 2 (k - 2) (Nat.le_refl 2)
          have hidx : 2 + (k - 2) = k := by omega
          rw [hidx, hkk3] at htail
          have ha1 := macmahon_a1_eq_two hA
          omega)
    rw [List.length_append, prefixList_length] at hub
    have hdrop_len := filteredPairSums_dropTopRow_len A r k hr_le
    have hident := two_add_mul_pred_ident k
    omega

/-! ### Section 5: Exact-Length-`t` Greedy Sequences `E_t` (`m5`, OEIS `A001651` / `A394576`) -/

/-- Exact-length-`t` greedy sequence (`m5` family `E_t`: `t = 2` is OEIS `A001651`,
    `t = 3` is OEIS `A394576`, `t = 4` is OEIS `A394676`). -/
structure IsExactLenGreedy (t : Nat) (A : Nat → Nat) : Prop where
  ht : 2 ≤ t
  h0 : A 0 = 1
  hmono : ∀ i j, i < j → A i < A j
  hvalid : ∀ k i, rangeSum A i t ≠ A k
  hleast : ∀ k x, 1 ≤ x → (∀ m < k, A m < x) → x < A k →
    ∃ i, i + t ≤ k ∧ rangeSum A i t = x

/-- Theorem 9a: Strict monotonicity of length-`t` window sums (`0` multiplicity collisions in `E_t`). -/
theorem exactLen_sums_strictMono {A : Nat → Nat} (hmono : ∀ i j, i < j → A i < A j)
    {i j : Nat} (hij : i < j) : ∀ len, 1 ≤ len → rangeSum A i len < rangeSum A j len
  | 0, h1 => by omega
  | 1, _ => by
    dsimp [rangeSum]
    have hlt := hmono i j hij
    omega
  | len + 2, _ => by
    have ih := exactLen_sums_strictMono hmono hij (len + 1) (by omega)
    have hlt := hmono (i + (len + 1)) (j + (len + 1)) (by omega)
    change rangeSum A i (len + 1) + A (i + (len + 1)) <
      rangeSum A j (len + 1) + A (j + (len + 1))
    omega

private theorem rangeSum_ge_mul_succ {A : Nat → Nat} (h0 : A 0 = 1)
    (hmono : ∀ x y, x < y → A x < A y) (i : Nat) :
    ∀ len, len * (i + 1) ≤ rangeSum A i len
  | 0 => by simp [rangeSum]
  | len + 1 => by
    have ih := rangeSum_ge_mul_succ h0 hmono i len
    have hterm := strictMono_ge_succ_pos (by omega) hmono (i + len)
    have hmul : (len + 1) * (i + 1) = len * (i + 1) + (i + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    dsimp [rangeSum]
    omega

def exactLenSumList (A : Nat → Nat) (t : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => rangeSum A m t :: exactLenSumList A t m

private theorem exactLenSumList_length (A : Nat → Nat) (t : Nat) :
    ∀ m, (exactLenSumList A t m).length = m
  | 0 => rfl
  | m + 1 => by dsimp [exactLenSumList]; rw [exactLenSumList_length A t m]

private theorem memNat_exactLenSumList (A : Nat → Nat) (t : Nat) :
    ∀ m i, i < m → memNat (exactLenSumList A t m) (rangeSum A i t) = true
  | 0, _, hi => by omega
  | m + 1, i, hi => by
    dsimp [exactLenSumList, memNat]
    by_cases him : i = m
    · subst him
      have hd : decide (rangeSum A i t = rangeSum A i t) = true := decide_eq_true rfl
      rw [hd]; rfl
    · have ih := memNat_exactLenSumList A t m i (by omega)
      rw [ih]
      cases decide (rangeSum A m t = rangeSum A i t) <;> rfl

/-- Theorem 9b: Universal linear `O(k)` upper bound `(t - 1) * (A k - 1) <= t * k` for every `E_t`
    (`t >= 2`), proving `a_{E_t}(n)/n` is bounded (`<= 2` for `A001651`, `<= 3/2` for `A394576`). -/
theorem exactLen_linear_upper {t : Nat} {A : Nat → Nat} (hE : IsExactLenGreedy t A) (k : Nat) :
    (t - 1) * (A k - 1) ≤ t * k := by
  let M := (A k - 1) / t
  let L := prefixList A k ++ exactLenSumList A t M
  have hall : countHits (memNat L) (A k - 1) = A k - 1 := by
    apply countHits_all_true
    intro y hy1 hy2
    dsimp [L]
    rw [memNat_append]
    have hbound : y ≤ A y := by
      have := strictMono_ge_succ_pos (by have := hE.h0; omega) hE.hmono y
      omega
    let ⟨m, _, hym, hprev⟩ := findFirstGeMono hE.hmono y y hbound
    by_cases heq : y = A m
    · have hmk : m < k := by
        by_cases hlt : m < k
        · exact hlt
        · have := strictMono_le hE.hmono (i := k) (j := m) (by omega)
          omega
      rw [heq, memNat_prefixList A k m hmk]
      rfl
    · have hlt : y < A m := by omega
      let ⟨i, _, hsum⟩ := hE.hleast m y hy1 hprev hlt
      have hge := rangeSum_ge_mul_succ hE.h0 hE.hmono i t
      rw [hsum] at hge
      have hiM : i < M := by
        dsimp [M]
        have h1 : t * (i + 1) ≤ A k - 1 := Nat.le_trans hge hy2
        have ht0 : 0 < t := by have := hE.ht; omega
        have hdiv : (t * (i + 1)) / t ≤ (A k - 1) / t := Nat.div_le_div_right h1
        have hmul_div : (t * (i + 1)) / t = i + 1 := by
          rw [Nat.mul_comm]
          exact Nat.mul_div_cancel (i + 1) ht0
        omega
      have hmem := memNat_exactLenSumList A t M i hiM
      rw [hsum] at hmem
      rw [hmem]
      cases memNat (prefixList A k) y <;> rfl
  have hle := countHits_memNat_le L (A k - 1)
  rw [hall] at hle
  dsimp [L] at hle
  rw [List.length_append, prefixList_length, exactLenSumList_length] at hle
  have hmul_le : t * M ≤ A k - 1 := Nat.mul_div_le (A k - 1) t
  have hmul_both : t * (A k - 1) ≤ t * (k + M) := Nat.mul_le_mul_left t hle
  rw [Nat.mul_add] at hmul_both
  have hsub : (t - 1) * (A k - 1) + (A k - 1) = t * (A k - 1) := by
    have ht1 : (t - 1) + 1 = t := by
      have := hE.ht; omega
    calc
      (t - 1) * (A k - 1) + (A k - 1) = (t - 1) * (A k - 1) + 1 * (A k - 1) := by rw [Nat.one_mul]
      _ = ((t - 1) + 1) * (A k - 1) := (Nat.add_mul (t - 1) 1 (A k - 1)).symm
      _ = t * (A k - 1) := by rw [ht1]
  omega

#print axioms isMacMahon_isCSF
#print axioms isGoodFor1FC_iff_isMacMahon
#print axioms macmahon_unique
#print axioms macmahon_disjoint_forbidden
#print axioms macmahon_or_forbidden
#print axioms isMacMahon_canonical
#print axioms no_periodic_csf
#print axioms csf_countSeq_step
#print axioms csf_countSeq_four_adic_upper
#print axioms csf_three_halves_lower
#print axioms macmahon_three_halves_lower
#print axioms macmahon_binomial_upper
#print axioms macmahon_teori_thm4_upper
#print axioms exactLen_sums_strictMono
#print axioms exactLen_linear_upper

end Erdos359OmDegerR1Audit
