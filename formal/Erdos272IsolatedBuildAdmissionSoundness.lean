/-!
# Erdos 272 Isolated Build Admission, Layer-Sync, and L4/L6 Deficit Soundness

SPDX-License-Identifier: MIT

Pure-Init Lean 4.36.0 constructive proofs (zero axioms) for the memory-bounded
sequential 5-layer scheduler (`L1, L2, L3, L4, L6`), unlinked workspace isolation,
strict SHA-256 layer synchronization into `formal/erdos272/`, and the combinatorial
deficit arithmetic underlying L4 and L6 in EYLEM-63669
(`STRAT-37F4894941` and `PAKET-E63669-L4L6-ISO-BUILD-20261205`).
-/

set_option autoImplicit false
set_option warningAsError true

namespace AlpLab.Erdos272IsolatedRecovery

/-- Total anonymous heap demand (in MiB) of `workers` concurrent Lean processes
each peaking at `peakRssMib`. -/
def workerMemoryDemand (workers peakRssMib : Nat) : Nat :=
  workers * peakRssMib

/-- Excess memory demand beyond `availRamMib` that must spill into swap or trigger OOM. -/
def swapSpillDemand (workers peakRssMib availRamMib : Nat) : Nat :=
  workerMemoryDemand workers peakRssMib - availRamMib

/-- Sequential 3-layer peak memory footprint across layers L1, L2, and L3. -/
def sequentialThreeLayerPeak (r1 r2 r3 : Nat) : Nat :=
  max r1 (max r2 r3)

/-- Sequential 5-layer peak memory footprint across layers L1, L2, L3, L4, and L6. -/
def sequentialFiveLayerPeak (r1 r2 r3 r4 r6 : Nat) : Nat :=
  max r1 (max r2 (max r3 (max r4 r6)))

/-- Filesystem inode descriptor tracking inode identifier and hardlink reference count. -/
structure InodeDescriptor where
  /-- Filesystem inode number. -/
  inode : Nat
  /-- POSIX st_nlink reference count. -/
  nlink : Nat

/-- Allocating an unlinked copy in an isolated workspace assigns a distinct inode with nlink = 1. -/
def freshIsolatedCopy (src : InodeDescriptor) : InodeDescriptor :=
  { inode := src.inode + 1, nlink := 1 }

/-- Verification seal required before syncing a compiled Lean layer into `formal/erdos272/`. -/
structure LayerSyncSeal where
  /-- Compiler exit status (`0` on clean build). -/
  exitCode : Nat
  /-- Whether `-DwarningAsError=true` was enforced during compilation. -/
  warningAsError : Bool
  /-- Whether kernel `#print axioms` reported any incomplete proof axiom. -/
  hasIncompleteAx : Bool
  /-- Source `.lean` SHA-256 digest representative. -/
  srcDigest : Nat
  /-- Synced destination `.lean` SHA-256 digest representative. -/
  dstDigest : Nat
  /-- Destination POSIX `st_nlink` count. -/
  dstNlink : Nat
  /-- Emitted `.olean` POSIX `st_nlink` count. -/
  oleanNlink : Nat

/-- Decidable admission predicate for synchronizing a compiled layer into `formal/erdos272/`. -/
def layerSyncAdmitted (s : LayerSyncSeal) : Bool :=
  (s.exitCode == 0) &&
  s.warningAsError &&
  (!s.hasIncompleteAx) &&
  (s.srcDigest == s.dstDigest) &&
  (s.dstNlink == 1) &&
  (s.oleanNlink == 1)

/-- A single-worker isolated build (`workers = 1`) causes zero swap spill whenever
`peakRssMib + reserveMib <= availRamMib`. -/
theorem single_worker_zero_swap_spill
    (peakRssMib reserveMib availRamMib : Nat)
    (hFit : peakRssMib + reserveMib <= availRamMib) :
    swapSpillDemand 1 peakRssMib availRamMib = 0 := by
  unfold swapSpillDemand workerMemoryDemand
  rw [Nat.one_mul]
  have hLe : peakRssMib <= peakRssMib + reserveMib := Nat.le_add_right peakRssMib reserveMib
  exact Nat.sub_eq_zero_of_le (Nat.le_trans hLe hFit)

/-- Parallel workers whose aggregate RSS exceeds `availRamMib` force strictly positive swap spill. -/
theorem parallel_workers_positive_swap_spill
    (workers peakRssMib availRamMib : Nat)
    (hExceed : availRamMib < workers * peakRssMib) :
    0 < swapSpillDemand workers peakRssMib availRamMib := by
  unfold swapSpillDemand workerMemoryDemand
  exact Nat.sub_pos_of_lt hExceed

/-- Cgroup slice memory cap strictly below `peakRssMib` forces strictly positive cgroup swap spill. -/
theorem cgroup_cap_below_rss_forces_spill
    (sliceCapMib peakRssMib : Nat)
    (hUnderCap : sliceCapMib < peakRssMib) :
    0 < peakRssMib - sliceCapMib := by
  exact Nat.sub_pos_of_lt hUnderCap

/-- Raising the cgroup slice memory cap at or above `peakRssMib` eliminates cgroup swap spill. -/
theorem cgroup_cap_above_rss_zero_spill
    (sliceCapMib peakRssMib : Nat)
    (hSafeCap : peakRssMib <= sliceCapMib) :
    peakRssMib - sliceCapMib = 0 := by
  exact Nat.sub_eq_zero_of_le hSafeCap

/-- Helper: maximum of two natural numbers never exceeds their sum. -/
theorem max_le_add (a b : Nat) : max a b <= a + b := by
  rw [Nat.max_def]
  split
  · exact Nat.le_add_left b a
  · exact Nat.le_add_right a b

/-- Helper: maximum of two bounded natural numbers stays within the same cap. -/
theorem max_le_of_le_of_le {a b cap : Nat} (ha : a <= cap) (hb : b <= cap) :
    max a b <= cap := by
  rw [Nat.max_def]
  split
  · exact hb
  · exact ha

/-- Sequential execution of L1, L2, and L3 never exceeds the concurrent memory sum `r1 + r2 + r3`. -/
theorem sequential_three_layer_peak_le_sum (r1 r2 r3 : Nat) :
    sequentialThreeLayerPeak r1 r2 r3 <= r1 + (r2 + r3) := by
  unfold sequentialThreeLayerPeak
  have h23 : max r2 r3 <= r2 + r3 := max_le_add r2 r3
  have h123 : max r1 (max r2 r3) <= r1 + max r2 r3 := max_le_add r1 (max r2 r3)
  exact Nat.le_trans h123 (Nat.add_le_add_left h23 r1)

/-- Sequential execution of L1, L2, L3, L4, and L6 stays within `sliceCapMib` whenever each
individual layer peak fits within `sliceCapMib` (`9216 MiB` for `MemoryMax=9G`). -/
theorem sequential_five_layer_peak_bounded
    (r1 r2 r3 r4 r6 sliceCapMib : Nat)
    (h1 : r1 <= sliceCapMib) (h2 : r2 <= sliceCapMib) (h3 : r3 <= sliceCapMib)
    (h4 : r4 <= sliceCapMib) (h6 : r6 <= sliceCapMib) :
    sequentialFiveLayerPeak r1 r2 r3 r4 r6 <= sliceCapMib := by
  unfold sequentialFiveLayerPeak
  exact max_le_of_le_of_le h1
    (max_le_of_le_of_le h2
      (max_le_of_le_of_le h3
        (max_le_of_le_of_le h4 h6)))

/-- Sequential execution of all 5 layers never exceeds their concurrent sum. -/
theorem sequential_five_layer_peak_le_sum (r1 r2 r3 r4 r6 : Nat) :
    sequentialFiveLayerPeak r1 r2 r3 r4 r6 <= r1 + (r2 + (r3 + (r4 + r6))) := by
  unfold sequentialFiveLayerPeak
  have h46 : max r4 r6 <= r4 + r6 := max_le_add r4 r6
  have h346 : max r3 (max r4 r6) <= r3 + (r4 + r6) :=
    Nat.le_trans (max_le_add r3 (max r4 r6)) (Nat.add_le_add_left h46 r3)
  have h2346 : max r2 (max r3 (max r4 r6)) <= r2 + (r3 + (r4 + r6)) :=
    Nat.le_trans (max_le_add r2 (max r3 (max r4 r6))) (Nat.add_le_add_left h346 r2)
  exact Nat.le_trans (max_le_add r1 (max r2 (max r3 (max r4 r6)))) (Nat.add_le_add_left h2346 r1)

/-- Fresh isolated copy guarantees `nlink = 1` and never aliases the source inode. -/
theorem fresh_isolated_copy_unaliased (src : InodeDescriptor) :
    (freshIsolatedCopy src).nlink = 1 ∧ (freshIsolatedCopy src).inode ≠ src.inode := by
  unfold freshIsolatedCopy
  constructor
  · rfl
  · intro hEq
    change src.inode + 1 = src.inode at hEq
    have hLt : src.inode < src.inode + 1 := Nat.lt_succ_self src.inode
    rw [hEq] at hLt
    exact Nat.lt_irrefl src.inode hLt

/-- Layer-sync admission guarantees clean exit, `-DwarningAsError=true`, zero incomplete axioms,
exact SHA-256 source-to-target identity, and `st_nlink = 1` on both `.lean` and `.olean`. -/
theorem layer_sync_admitted_sound (s : LayerSyncSeal) (h : layerSyncAdmitted s = true) :
    s.exitCode = 0 ∧
    s.warningAsError = true ∧
    s.hasIncompleteAx = false ∧
    s.srcDigest = s.dstDigest ∧
    s.dstNlink = 1 ∧
    s.oleanNlink = 1 := by
  unfold layerSyncAdmitted at h
  cases hExit : (s.exitCode == 0)
  · rw [hExit] at h; contradiction
  · cases hWae : s.warningAsError
    · rw [hExit, hWae] at h; contradiction
    · cases hInc : s.hasIncompleteAx
      · cases hSha : (s.srcDigest == s.dstDigest)
        · rw [hExit, hWae, hInc, hSha] at h; contradiction
        · cases hDst : (s.dstNlink == 1)
          · rw [hExit, hWae, hInc, hSha, hDst] at h; contradiction
          · cases hOl : (s.oleanNlink == 1)
            · rw [hExit, hWae, hInc, hSha, hDst, hOl] at h; contradiction
            · exact ⟨Nat.eq_of_beq_eq_true hExit, rfl, rfl,
                Nat.eq_of_beq_eq_true hSha, Nat.eq_of_beq_eq_true hDst,
                Nat.eq_of_beq_eq_true hOl⟩
      · rw [hExit, hWae, hInc] at h; contradiction

/-- L4 strict deficit inequality: when the antipodal good pair `{-dmax, +dmax}` is omitted
from `K_C` (`kcCard + 1 <= choose2Cz`) and `dWideCard <= czCard`, the total budget obeys
`(kcCard + dWideCard) + 1 <= choose2Cz + czCard`. -/
theorem l4_good_pair_strict_deficit
    (kcCard dWideCard choose2Cz czCard : Nat)
    (hGoodPair : kcCard + 1 <= choose2Cz)
    (hWide : dWideCard <= czCard) :
    (kcCard + dWideCard) + 1 <= choose2Cz + czCard := by
  have hRearr : (kcCard + dWideCard) + 1 = (kcCard + 1) + dWideCard := by
    rw [Nat.add_assoc, Nat.add_comm dWideCard 1, ← Nat.add_assoc]
  rw [hRearr]
  exact Nat.add_le_add hGoodPair hWide

/-- L6 `N = 17` witness cardinality identity: `17 * 16 / 2 - 2 = 134` and `12 + 111 + 11 = 134`. -/
theorem l6_witness_17_partition_identity :
    17 * 16 / 2 - 2 = 134 ∧ 12 + 111 + 11 = 134 := by
  exact ⟨rfl, rfl⟩

#print axioms single_worker_zero_swap_spill
#print axioms sequential_five_layer_peak_bounded
#print axioms sequential_five_layer_peak_le_sum
#print axioms fresh_isolated_copy_unaliased
#print axioms layer_sync_admitted_sound
#print axioms l4_good_pair_strict_deficit
#print axioms l6_witness_17_partition_identity

/-- Sequential 6-layer peak memory footprint across all six Erdos 272 layers L1..L6. -/
def sequentialSixLayerPeak (r1 r2 r3 r4 r5 r6 : Nat) : Nat :=
  max r1 (sequentialFiveLayerPeak r2 r3 r4 r5 r6)

/-- Sequential execution of all six layers (L1, L2, L3, L4, L5, L6) stays within `sliceCapMib`
whenever each individual layer peak fits within `sliceCapMib` (`9216 MiB` for `MemoryMax=9G`). -/
theorem sequential_six_layer_peak_bounded
    (r1 r2 r3 r4 r5 r6 sliceCapMib : Nat)
    (h1 : r1 <= sliceCapMib) (h2 : r2 <= sliceCapMib) (h3 : r3 <= sliceCapMib)
    (h4 : r4 <= sliceCapMib) (h5 : r5 <= sliceCapMib) (h6 : r6 <= sliceCapMib) :
    sequentialSixLayerPeak r1 r2 r3 r4 r5 r6 <= sliceCapMib := by
  unfold sequentialSixLayerPeak
  exact max_le_of_le_of_le h1 (sequential_five_layer_peak_bounded r2 r3 r4 r5 r6 sliceCapMib h2 h3 h4 h5 h6)

/-- Sequential execution of all six layers never exceeds their concurrent sum. -/
theorem sequential_six_layer_peak_le_sum (r1 r2 r3 r4 r5 r6 : Nat) :
    sequentialSixLayerPeak r1 r2 r3 r4 r5 r6 <= r1 + (r2 + (r3 + (r4 + (r5 + r6)))) := by
  unfold sequentialSixLayerPeak
  have h5 : sequentialFiveLayerPeak r2 r3 r4 r5 r6 <= r2 + (r3 + (r4 + (r5 + r6))) :=
    sequential_five_layer_peak_le_sum r2 r3 r4 r5 r6
  exact Nat.le_trans (max_le_add r1 (sequentialFiveLayerPeak r2 r3 r4 r5 r6)) (Nat.add_le_add_left h5 r1)

/-- L5 wide-step span bound: if `{-2*d, 2*d}` fits inside `[1 - z, n - z]`
(meaning `2 * d + 1 <= z` and `z + 2 * d <= n`), then `4 * d + 1 <= n`. -/
theorem l5_wide_step_four_mul_bound
    (n z d : Nat)
    (hLeft : 2 * d + 1 <= z)
    (hRight : z + 2 * d <= n) :
    4 * d + 1 <= n := by
  have hSum : (2 * d + 1) + 2 * d <= z + 2 * d := Nat.add_le_add_right hLeft (2 * d)
  have hFour : (2 * d + 1) + 2 * d = 4 * d + 1 := by
    rw [Nat.add_right_comm (2 * d) 1 (2 * d), ← Nat.add_mul 2 2 d]
  rw [hFour] at hSum
  exact Nat.le_trans hSum hRight

/-- Below `n = 17` (`n <= 16`), every wide step `d` satisfies `d <= 3`; `d = 4` first unlocks at `n = 17, z = 9`. -/
theorem l5_sub17_max_three_wide_steps
    (n z d : Nat)
    (hN : n <= 16)
    (hLeft : 2 * d + 1 <= z)
    (hRight : z + 2 * d <= n) :
    d <= 3 := by
  have h4 : 4 * d + 1 <= 16 := Nat.le_trans (l5_wide_step_four_mul_bound n z d hLeft hRight) hN
  match d with
  | 0 => exact Nat.zero_le 3
  | 1 => exact Nat.succ_le_succ (Nat.zero_le 2)
  | 2 => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))
  | 3 => exact Nat.le_refl 3
  | d' + 4 =>
    have hge17 : 17 <= 4 * (d' + 4) + 1 := by
      rw [Nat.mul_add 4 d' 4]
      change 17 <= 4 * d' + 16 + 1
      rw [Nat.add_assoc (4 * d') 16 1]
      exact Nat.le_add_left 17 (4 * d')
    exact False.elim (Nat.not_lt_of_ge h4 hge17)

/-- L5 universal 2-deficit assembly across Case 1 (`dWideCard + 2 <= czCard`),
Case 2 (`dWideCard <= czCard` and `kcCard + 2 <= choose2Cz`), and
Case 3 (`dWideCard + 1 <= czCard` and `zCrCard + 1 <= kOnlyCrCard`). -/
theorem l5_three_case_deficit_two_sound
    (dWideCard kcCard zCrCard czCard choose2Cz kOnlyCrCard : Nat)
    (hKc : kcCard <= choose2Cz)
    (hZcr : zCrCard <= kOnlyCrCard)
    (hCases :
      (dWideCard + 2 <= czCard) ∨
      (dWideCard <= czCard ∧ kcCard + 2 <= choose2Cz) ∨
      (dWideCard + 1 <= czCard ∧ zCrCard + 1 <= kOnlyCrCard)) :
    (dWideCard + kcCard + zCrCard) + 2 <= czCard + choose2Cz + kOnlyCrCard := by
  rcases hCases with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
  · have hRearr : (dWideCard + kcCard + zCrCard) + 2 = (dWideCard + 2) + kcCard + zCrCard := by
      rw [Nat.add_assoc (dWideCard + kcCard) zCrCard 2, Nat.add_comm zCrCard 2,
        ← Nat.add_assoc (dWideCard + kcCard) 2 zCrCard,
        Nat.add_assoc dWideCard kcCard 2, Nat.add_comm kcCard 2,
        ← Nat.add_assoc dWideCard 2 kcCard]
    rw [hRearr]
    exact Nat.add_le_add (Nat.add_le_add h1 hKc) hZcr
  · have hRearr : (dWideCard + kcCard + zCrCard) + 2 = dWideCard + (kcCard + 2) + zCrCard := by
      rw [Nat.add_assoc (dWideCard + kcCard) zCrCard 2, Nat.add_comm zCrCard 2,
        ← Nat.add_assoc (dWideCard + kcCard) 2 zCrCard, Nat.add_assoc dWideCard kcCard 2]
    rw [hRearr]
    exact Nat.add_le_add (Nat.add_le_add h2a h2b) hZcr
  · have hRearr : (dWideCard + kcCard + zCrCard) + 2 = (dWideCard + 1) + kcCard + (zCrCard + 1) := by
      change (dWideCard + kcCard + zCrCard) + (1 + 1) = (dWideCard + 1) + kcCard + (zCrCard + 1)
      rw [← Nat.add_assoc (dWideCard + kcCard + zCrCard) 1 1,
        Nat.add_assoc (dWideCard + kcCard) zCrCard 1, Nat.add_comm zCrCard 1,
        ← Nat.add_assoc (dWideCard + kcCard) 1 zCrCard,
        Nat.add_assoc dWideCard kcCard 1, Nat.add_comm kcCard 1,
        ← Nat.add_assoc dWideCard 1 kcCard,
        Nat.add_assoc ((dWideCard + 1) + kcCard) zCrCard 1, Nat.add_comm 1 zCrCard]
    rw [hRearr]
    exact Nat.add_le_add (Nat.add_le_add h3a hKc) h3b

/-- L5 `n <= 16` strict 3-deficit bound (`|G| <= C(N,2) - 3` regime): when each surviving
branch contributes at least `3` units of combined deficit across `dWideCard`, `kcCard`, and `zCrCard`. -/
theorem l5_sub16_deficit_three_sound
    (dWideCard kcCard zCrCard czCard choose2Cz kOnlyCrCard : Nat)
    (hKc : kcCard <= choose2Cz)
    (hZcr : zCrCard <= kOnlyCrCard)
    (hBranches :
      (dWideCard + 3 <= czCard) ∨
      (dWideCard + 2 <= czCard ∧ kcCard + 1 <= choose2Cz) ∨
      (dWideCard + 2 <= czCard ∧ zCrCard + 1 <= kOnlyCrCard) ∨
      (dWideCard + 1 <= czCard ∧ kcCard + 2 <= choose2Cz)) :
    (dWideCard + kcCard + zCrCard) + 3 <= czCard + choose2Cz + kOnlyCrCard := by
  rcases hBranches with hb1 | ⟨hb2a, hb2b⟩ | ⟨hb3a, hb3b⟩ | ⟨hb4a, hb4b⟩
  · have hRearr : (dWideCard + kcCard + zCrCard) + 3 = (dWideCard + 3) + kcCard + zCrCard := by
      rw [Nat.add_assoc (dWideCard + kcCard) zCrCard 3, Nat.add_comm zCrCard 3,
        ← Nat.add_assoc (dWideCard + kcCard) 3 zCrCard,
        Nat.add_assoc dWideCard kcCard 3, Nat.add_comm kcCard 3,
        ← Nat.add_assoc dWideCard 3 kcCard]
    rw [hRearr]
    exact Nat.add_le_add (Nat.add_le_add hb1 hKc) hZcr
  · have hRearr : (dWideCard + kcCard + zCrCard) + 3 = (dWideCard + 2) + (kcCard + 1) + zCrCard := by
      change (dWideCard + kcCard + zCrCard) + (2 + 1) = (dWideCard + 2) + (kcCard + 1) + zCrCard
      rw [Nat.add_assoc (dWideCard + kcCard) zCrCard (2 + 1), Nat.add_comm zCrCard (2 + 1),
        ← Nat.add_assoc (dWideCard + kcCard) (2 + 1) zCrCard,
        ← Nat.add_assoc (dWideCard + kcCard) 2 1,
        Nat.add_assoc dWideCard kcCard 2, Nat.add_comm kcCard 2,
        ← Nat.add_assoc dWideCard 2 kcCard,
        Nat.add_assoc (dWideCard + 2) kcCard 1]
    rw [hRearr]
    exact Nat.add_le_add (Nat.add_le_add hb2a hb2b) hZcr
  · have hRearr : (dWideCard + kcCard + zCrCard) + 3 = (dWideCard + 2) + kcCard + (zCrCard + 1) := by
      change (dWideCard + kcCard + zCrCard) + (2 + 1) = (dWideCard + 2) + kcCard + (zCrCard + 1)
      rw [← Nat.add_assoc (dWideCard + kcCard + zCrCard) 2 1,
        Nat.add_assoc (dWideCard + kcCard) zCrCard 2, Nat.add_comm zCrCard 2,
        ← Nat.add_assoc (dWideCard + kcCard) 2 zCrCard,
        Nat.add_assoc dWideCard kcCard 2, Nat.add_comm kcCard 2,
        ← Nat.add_assoc dWideCard 2 kcCard,
        Nat.add_assoc ((dWideCard + 2) + kcCard) zCrCard 1]
    rw [hRearr]
    exact Nat.add_le_add (Nat.add_le_add hb3a hKc) hb3b
  · have hRearr : (dWideCard + kcCard + zCrCard) + 3 = (dWideCard + 1) + (kcCard + 2) + zCrCard := by
      change (dWideCard + kcCard + zCrCard) + (1 + 2) = (dWideCard + 1) + (kcCard + 2) + zCrCard
      rw [Nat.add_assoc (dWideCard + kcCard) zCrCard (1 + 2), Nat.add_comm zCrCard (1 + 2),
        ← Nat.add_assoc (dWideCard + kcCard) (1 + 2) zCrCard,
        ← Nat.add_assoc (dWideCard + kcCard) 1 2,
        Nat.add_assoc dWideCard kcCard 1, Nat.add_comm kcCard 1,
        ← Nat.add_assoc dWideCard 1 kcCard,
        Nat.add_assoc (dWideCard + 1) kcCard 2]
    rw [hRearr]
    exact Nat.add_le_add (Nat.add_le_add hb4a hb4b) hZcr

/-- Inductive cardinality identity for the `N -> N + 1` avoider step extension:
`(N.choose 2 - 2) + N = (N + 1).choose 2 - 2` whenever `choose2Succ = choose2N + n` and `gCard + 2 = choose2N`. -/
theorem l5_step_extension_deficit_invariant
    (n choose2N choose2Succ gCard : Nat)
    (hChoose : choose2Succ = choose2N + n)
    (hDef : gCard + 2 = choose2N) :
    (gCard + n) + 2 = choose2Succ := by
  rw [Nat.add_right_comm gCard n 2, hDef, hChoose]

#print axioms sequential_six_layer_peak_bounded
#print axioms sequential_six_layer_peak_le_sum
#print axioms l5_wide_step_four_mul_bound
#print axioms l5_sub17_max_three_wide_steps
#print axioms l5_three_case_deficit_two_sound
#print axioms l5_sub16_deficit_three_sound
#print axioms l5_step_extension_deficit_invariant

/-- Sequential 8-layer peak memory footprint across `L1..L6`, `L5L6_SHARP`, and `L7`. -/
def sequentialEightLayerPeak (r1 r2 r3 r4 r5 r6 rSharp r7 : Nat) : Nat :=
  max r1 (max r2 (sequentialSixLayerPeak r3 r4 r5 r6 rSharp r7))

/-- Sequential execution of all 8 verified layers stays within `sliceCapMib` whenever each
individual layer peak fits within `sliceCapMib` (`9216 MiB` for `MemoryMax=9G`). -/
theorem sequential_eight_layer_peak_bounded
    (r1 r2 r3 r4 r5 r6 rSharp r7 sliceCapMib : Nat)
    (h1 : r1 <= sliceCapMib) (h2 : r2 <= sliceCapMib) (h3 : r3 <= sliceCapMib)
    (h4 : r4 <= sliceCapMib) (h5 : r5 <= sliceCapMib) (h6 : r6 <= sliceCapMib)
    (hSharp : rSharp <= sliceCapMib) (h7 : r7 <= sliceCapMib) :
    sequentialEightLayerPeak r1 r2 r3 r4 r5 r6 rSharp r7 <= sliceCapMib := by
  unfold sequentialEightLayerPeak
  exact max_le_of_le_of_le h1
    (max_le_of_le_of_le h2
      (sequential_six_layer_peak_bounded r3 r4 r5 r6 rSharp r7 sliceCapMib h3 h4 h5 h6 hSharp h7))

/-- Lossless neighborhood-private bad-pair peeling soundness: removing a candidate `A`
from an AP-compatible clique of size `zRest + 1` whenever `A` contributes `p >= 1`
private bad `Q`-pairs (`kqWithA = kqWithoutA + p`) never decreases net gain `|Z| - |K_Q(Z)|`. -/
theorem private_bad_pair_peel_preserves_net_gain
    (zRest kqWithoutA p : Nat)
    (hp : 1 <= p) :
    (zRest + 1) - (kqWithoutA + p) <= zRest - kqWithoutA := by
  have hge : kqWithoutA + 1 <= kqWithoutA + p := Nat.add_le_add_left hp kqWithoutA
  have hsub : (zRest + 1) - (kqWithoutA + p) <= (zRest + 1) - (kqWithoutA + 1) :=
    Nat.sub_le_sub_left hge (zRest + 1)
  rw [Nat.succ_sub_succ_eq_sub zRest kqWithoutA] at hsub
  exact hsub

/-- Inductive 3-deficit step-extension identity (`C(N, 2) - 3` plateau for sub-17 `c = 4`
and `N >= 13` `c = 5` families): `(gCard + n) + 3 = choose2Succ` when `gCard + 3 = choose2N`. -/
theorem c5_deficit_three_step_extension_invariant
    (n choose2N choose2Succ gCard : Nat)
    (hChoose : choose2Succ = choose2N + n)
    (hDef : gCard + 3 = choose2N) :
    (gCard + n) + 3 = choose2Succ := by
  rw [Nat.add_right_comm gCard n 3, hDef, hChoose]

/-- L7 base-witness cardinality identities: `9 * 8 / 2 - 3 = 33` and `13 * 12 / 2 - 3 = 75`. -/
theorem l7_witness_9_and_13_identities :
    9 * 8 / 2 - 3 = 33 ∧ 13 * 12 / 2 - 3 = 75 := by
  exact ⟨rfl, rfl⟩

#print axioms sequential_eight_layer_peak_bounded
#print axioms private_bad_pair_peel_preserves_net_gain
#print axioms c5_deficit_three_step_extension_invariant
#print axioms l7_witness_9_and_13_identities

end AlpLab.Erdos272IsolatedRecovery
