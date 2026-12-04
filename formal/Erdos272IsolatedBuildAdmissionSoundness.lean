/-!
# Erdos 272 Isolated Build Admission and Hardlink-Safe Recovery Soundness

SPDX-License-Identifier: MIT

Pure-Init Lean 4.36.0 constructive proofs (zero axioms) for the memory-bounded
sequential layer scheduler and unlinked workspace isolation gate used in
EYLEM-63669 (STRAT-37F4894941).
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

/-- Filesystem inode descriptor tracking inode identifier and hardlink reference count. -/
structure InodeDescriptor where
  /-- Filesystem inode number. -/
  inode : Nat
  /-- POSIX st_nlink reference count. -/
  nlink : Nat

/-- Allocating an unlinked copy in an isolated workspace assigns a distinct inode with nlink = 1. -/
def freshIsolatedCopy (src : InodeDescriptor) : InodeDescriptor :=
  { inode := src.inode + 1, nlink := 1 }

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

/-- Sequential execution of L1, L2, and L3 never exceeds the concurrent memory sum `r1 + r2 + r3`. -/
theorem sequential_three_layer_peak_le_sum (r1 r2 r3 : Nat) :
    sequentialThreeLayerPeak r1 r2 r3 <= r1 + (r2 + r3) := by
  unfold sequentialThreeLayerPeak
  have h23 : max r2 r3 <= r2 + r3 := max_le_add r2 r3
  have h123 : max r1 (max r2 r3) <= r1 + max r2 r3 := max_le_add r1 (max r2 r3)
  exact Nat.le_trans h123 (Nat.add_le_add_left h23 r1)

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

end AlpLab.Erdos272IsolatedRecovery
