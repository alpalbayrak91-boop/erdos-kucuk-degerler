/-
  SPDX-License-Identifier: MIT
  AnchorPrefixDedupSoundness.lean
  Pure-Init Lean 4.36.0 soundness proofs for prefix-invariant queue deduplication,
  closed-PR target filtering, offline-worker gating, and active-target coverage.
-/
set_option autoImplicit false
set_option warningAsError true

namespace QueueDedupGate

/-- A token in a dispatch prompt: `(isMetaTag, tokenId)`. -/
abbrev TaggedToken := Bool × Nat

/-- Strip all leading metadata wrapper tags `(true, _)` from a token stream. -/
def stripLeadingTags : List TaggedToken → List TaggedToken
  | [] => []
  | (true, _) :: rest => stripLeadingTags rest
  | (false, tok) :: rest => (false, tok) :: rest

/-- Theorem 1: Stripping leading metadata tags is idempotent. -/
theorem stripLeadingTags_idem (xs : List TaggedToken) :
    stripLeadingTags (stripLeadingTags xs) = stripLeadingTags xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk isMeta tok =>
      cases isMeta with
      | false => rfl
      | true => exact ih

/-- Theorem 2: Prepending a metadata wrapper tag leaves the stripped stream unchanged. -/
theorem stripLeadingTags_prepend_meta (tag : Nat) (xs : List TaggedToken) :
    stripLeadingTags ((true, tag) :: xs) = stripLeadingTags xs :=
  rfl

/-- Map a list of metadata tag IDs into leading tagged tokens. -/
def wrapMetaPrefix (tags : List Nat) (xs : List TaggedToken) : List TaggedToken :=
  tags.map (fun t => (true, t)) ++ xs

/-- Theorem 3: Prepending any finite sequence of metadata wrapper tags is invariant
    under `stripLeadingTags`. -/
theorem stripLeadingTags_wrapMetaPrefix (tags : List Nat) (xs : List TaggedToken) :
    stripLeadingTags (wrapMetaPrefix tags xs) = stripLeadingTags xs := by
  induction tags with
  | nil => rfl
  | cons t ts ih =>
    simpa [wrapMetaPrefix, stripLeadingTags] using ih

/-- Queue item representation with canonical target anchor and assigned worker slot. -/
structure QueueItem where
  itemId : Nat
  anchor : Nat
  worker : Nat
  tokens : List TaggedToken
  deriving DecidableEq, Repr

/-- Boolean membership on `List Nat` using `=` so proofs stay constructive. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else memNat x ys

theorem memNat_cons_self (x : Nat) (ys : List Nat) :
    memNat x (x :: ys) = true := by
  simp [memNat]

theorem memNat_mono_cons (x a : Nat) (ys : List Nat)
    (h : memNat x ys = true) : memNat x (a :: ys) = true := by
  simp [memNat]
  by_cases hxa : x = a
  · simp [hxa]
  · simp [hxa, h]

/-- Deterministic single-pass admission gate:
    drops items whose anchor is already closed/merged, already seen, or pinned
    to an offline worker slot. -/
def admitTasks (closedSet offlineSet seen : List Nat) : List QueueItem → List QueueItem
  | [] => []
  | item :: rest =>
    if memNat item.anchor closedSet then
      admitTasks closedSet offlineSet seen rest
    else if memNat item.worker offlineSet then
      admitTasks closedSet offlineSet seen rest
    else if memNat item.anchor seen then
      admitTasks closedSet offlineSet seen rest
    else
      item :: admitTasks closedSet offlineSet (item.anchor :: seen) rest

/-- Theorem 4: Admitted items never target a closed/merged anchor. -/
theorem admitTasks_excludes_closed (closedSet offlineSet seen : List Nat)
    (items : List QueueItem) (x : QueueItem)
    (hx : x ∈ admitTasks closedSet offlineSet seen items) :
    memNat x.anchor closedSet = false := by
  induction items generalizing seen with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [admitTasks] at hx
    by_cases hc : memNat hd.anchor closedSet = true
    · simp only [hc, ↓reduceIte] at hx
      exact ih seen hx
    · have hcf : memNat hd.anchor closedSet = false :=
        Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hx
      by_cases ho : memNat hd.worker offlineSet = true
      · simp only [ho, ↓reduceIte] at hx
        exact ih seen hx
      · have hof : memNat hd.worker offlineSet = false :=
          Bool.eq_false_iff.mpr ho
        simp only [hof, Bool.false_eq_true, ↓reduceIte] at hx
        by_cases hs : memNat hd.anchor seen = true
        · simp only [hs, ↓reduceIte] at hx
          exact ih seen hx
        · have hsf : memNat hd.anchor seen = false :=
            Bool.eq_false_iff.mpr hs
          simp only [hsf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
          rcases hx with rfl | hrest
          · exact hcf
          · exact ih (hd.anchor :: seen) hrest

/-- Theorem 5: Admitted items never target an offline worker slot. -/
theorem admitTasks_excludes_offline (closedSet offlineSet seen : List Nat)
    (items : List QueueItem) (x : QueueItem)
    (hx : x ∈ admitTasks closedSet offlineSet seen items) :
    memNat x.worker offlineSet = false := by
  induction items generalizing seen with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [admitTasks] at hx
    by_cases hc : memNat hd.anchor closedSet = true
    · simp only [hc, ↓reduceIte] at hx
      exact ih seen hx
    · have hcf : memNat hd.anchor closedSet = false :=
        Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hx
      by_cases ho : memNat hd.worker offlineSet = true
      · simp only [ho, ↓reduceIte] at hx
        exact ih seen hx
      · have hof : memNat hd.worker offlineSet = false :=
          Bool.eq_false_iff.mpr ho
        simp only [hof, Bool.false_eq_true, ↓reduceIte] at hx
        by_cases hs : memNat hd.anchor seen = true
        · simp only [hs, ↓reduceIte] at hx
          exact ih seen hx
        · have hsf : memNat hd.anchor seen = false :=
            Bool.eq_false_iff.mpr hs
          simp only [hsf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
          rcases hx with rfl | hrest
          · exact hof
          · exact ih (hd.anchor :: seen) hrest

/-- Theorem 6: Admitted items never collide with any anchor already in `seen`. -/
theorem admitTasks_disjoint_seen (closedSet offlineSet seen : List Nat)
    (items : List QueueItem) (x : QueueItem)
    (hx : x ∈ admitTasks closedSet offlineSet seen items) :
    memNat x.anchor seen = false := by
  induction items generalizing seen with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [admitTasks] at hx
    by_cases hc : memNat hd.anchor closedSet = true
    · simp only [hc, ↓reduceIte] at hx
      exact ih seen hx
    · have hcf : memNat hd.anchor closedSet = false :=
        Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hx
      by_cases ho : memNat hd.worker offlineSet = true
      · simp only [ho, ↓reduceIte] at hx
        exact ih seen hx
      · have hof : memNat hd.worker offlineSet = false :=
          Bool.eq_false_iff.mpr ho
        simp only [hof, Bool.false_eq_true, ↓reduceIte] at hx
        by_cases hs : memNat hd.anchor seen = true
        · simp only [hs, ↓reduceIte] at hx
          exact ih seen hx
        · have hsf : memNat hd.anchor seen = false :=
            Bool.eq_false_iff.mpr hs
          simp only [hsf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
          rcases hx with rfl | hrest
          · exact hsf
          · have hsub : memNat x.anchor (hd.anchor :: seen) = false :=
              ih (hd.anchor :: seen) hrest
            by_cases hxs : memNat x.anchor seen = true
            · have htrue : memNat x.anchor (hd.anchor :: seen) = true :=
                memNat_mono_cons x.anchor hd.anchor seen hxs
              rw [htrue] at hsub
              cases hsub
            · exact Bool.eq_false_iff.mpr hxs

/-- Theorem 7: Pairwise anchor uniqueness across all admitted items. -/
theorem admitTasks_pairwise_distinct_anchors (closedSet offlineSet seen : List Nat)
    (items : List QueueItem) :
    List.Pairwise (fun a b => a.anchor ≠ b.anchor)
      (admitTasks closedSet offlineSet seen items) := by
  induction items generalizing seen with
  | nil => exact List.Pairwise.nil
  | cons hd tl ih =>
    simp only [admitTasks]
    by_cases hc : memNat hd.anchor closedSet = true
    · simp only [hc, ↓reduceIte]; exact ih seen
    · have hcf : memNat hd.anchor closedSet = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      by_cases ho : memNat hd.worker offlineSet = true
      · simp only [ho, ↓reduceIte]; exact ih seen
      · have hof : memNat hd.worker offlineSet = false := Bool.eq_false_iff.mpr ho
        simp only [hof, Bool.false_eq_true, ↓reduceIte]
        by_cases hs : memNat hd.anchor seen = true
        · simp only [hs, ↓reduceIte]; exact ih seen
        · have hsf : memNat hd.anchor seen = false := Bool.eq_false_iff.mpr hs
          simp only [hsf, Bool.false_eq_true, ↓reduceIte]
          refine List.Pairwise.cons ?_ (ih (hd.anchor :: seen))
          intro b hb heq
          have hdisj : memNat b.anchor (hd.anchor :: seen) = false :=
            admitTasks_disjoint_seen closedSet offlineSet (hd.anchor :: seen) tl b hb
          rw [← heq, memNat_cons_self] at hdisj
          cases hdisj

/-- Theorem 8: Coverage preservation — every active item on an online worker has its
    anchor either already in `seen` or represented in `admitTasks`. -/
theorem admitTasks_preserves_active_anchor (closedSet offlineSet seen : List Nat)
    (items : List QueueItem) (x : QueueItem)
    (hx : x ∈ items)
    (hclosed : memNat x.anchor closedSet = false)
    (hoffline : memNat x.worker offlineSet = false) :
    memNat x.anchor seen = true ∨
      ∃ y, y ∈ admitTasks closedSet offlineSet seen items ∧ y.anchor = x.anchor := by
  induction items generalizing seen with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.mem_cons] at hx
    simp only [admitTasks]
    by_cases hc : memNat hd.anchor closedSet = true
    · simp only [hc, ↓reduceIte]
      rcases hx with rfl | htl
      · rw [hc] at hclosed; cases hclosed
      · exact ih seen htl
    · have hcf : memNat hd.anchor closedSet = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      by_cases ho : memNat hd.worker offlineSet = true
      · simp only [ho, ↓reduceIte]
        rcases hx with rfl | htl
        · rw [ho] at hoffline; cases hoffline
        · exact ih seen htl
      · have hof : memNat hd.worker offlineSet = false := Bool.eq_false_iff.mpr ho
        simp only [hof, Bool.false_eq_true, ↓reduceIte]
        by_cases hs : memNat hd.anchor seen = true
        · simp only [hs, ↓reduceIte]
          rcases hx with rfl | htl
          · exact Or.inl hs
          · exact ih seen htl
        · have hsf : memNat hd.anchor seen = false := Bool.eq_false_iff.mpr hs
          simp only [hsf, Bool.false_eq_true, ↓reduceIte]
          rcases hx with rfl | htl
          · exact Or.inr ⟨x, by simp, rfl⟩
          · rcases ih (hd.anchor :: seen) htl with hseen2 | ⟨y, hy, hya⟩
            · simp only [memNat] at hseen2
              by_cases hxhd : x.anchor = hd.anchor
              · exact Or.inr ⟨hd, by simp, hxhd.symm⟩
              · simp only [hxhd, ↓reduceIte] at hseen2
                exact Or.inl hseen2
            · exact Or.inr ⟨y, by simp [hy], hya⟩

/-- Theorem 9: Admission never increases queue length. -/
theorem admitTasks_length_le (closedSet offlineSet seen : List Nat)
    (items : List QueueItem) :
    (admitTasks closedSet offlineSet seen items).length ≤ items.length := by
  induction items generalizing seen with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    simp only [admitTasks, List.length_cons]
    split
    · exact Nat.le_succ_of_le (ih seen)
    · split
      · exact Nat.le_succ_of_le (ih seen)
      · split
        · exact Nat.le_succ_of_le (ih seen)
        · simp only [List.length_cons]
          exact Nat.succ_le_succ (ih (hd.anchor :: seen))

#print axioms stripLeadingTags_idem
#print axioms stripLeadingTags_prepend_meta
#print axioms stripLeadingTags_wrapMetaPrefix
#print axioms memNat_cons_self
#print axioms memNat_mono_cons
#print axioms admitTasks_excludes_closed
#print axioms admitTasks_excludes_offline
#print axioms admitTasks_disjoint_seen
#print axioms admitTasks_pairwise_distinct_anchors
#print axioms admitTasks_preserves_active_anchor
#print axioms admitTasks_length_le

end QueueDedupGate
