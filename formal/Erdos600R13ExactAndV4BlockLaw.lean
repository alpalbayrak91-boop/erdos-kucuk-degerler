/-
Erdos Problem #600 (r = 13): Universal Complement-Degree Duality Laws, V4 Clique-Block
Isolation Bounds at n = 22 (s = 8), and Finite Witness Verification for n = 21..24.

Toolchain: Pure-Init Lean 4.36.0 (`lean --trust=0 -DwarningAsError=true`), zero Mathlib import.
Part I contains 15 universal symbolic theorems proved by `omega` / case-splitting over all Nat.
Part II contains O(1) SWAR UInt32 bitmask finite witness checks (`decide`) for G_21..G_24.
-/

namespace Erdos600R13ExactAndV4BlockLaw

/-! ## Part I: Universal Symbolic Complement & Degree-Partition Laws -/

/-- Complement triangle-count duality: for a non-edge `uv` of `H` with `|N_H(u) ∪ N_H(v)| = u_sz`,
    the triangle count `(n - 2) - u_sz` in `G = complement(H)` is at most `r - 1`
    if and only if `u_sz ≥ (n - 2) - (r - 1)`. -/
theorem complement_triangle_duality_law (n r u_sz : Nat)
    (_hu : u_sz ≤ n - 2) :
    (n - 2) - u_sz ≤ r - 1 ↔ (n - 2) - (r - 1) ≤ u_sz := by
  omega

/-- Closed-neighborhood disjoint-union degree law: if `v0` has degree `d0` in `H` and `b ∉ N_H[v0]`
    has `dB` neighbors outside `N_H[v0]`, then `|N_H(v0) ∪ N_H(b)| = d0 + dB ≥ s → dB ≥ s - d0`. -/
theorem closed_nbhd_disjoint_union_law (d0 dB s : Nat)
    (h : s ≤ d0 + dB) :
    s - d0 ≤ dB := by
  omega

/-- Predicate capturing the Ore-type complement degree-sum invariant on an `n`-vertex graph `H`
    with minimum degree `d0` and degree sum `two_m = 2 * |E(H)|`. -/
def OreValid (n s d0 two_m : Nat) : Prop :=
  d0 < n ∧
  (s ≤ 2 * d0 → n * d0 ≤ two_m) ∧
  (2 * d0 < s → (d0 + 1) * d0 + (n - 1 - d0) * (s - d0) ≤ two_m)

/-- Universal Ore lower bound for `(n, r) = (15, 13)` (`s = 1`): `2m ≥ 14` (`m ≥ 7`) for all `d0`. -/
theorem ore_lb_n15_s1 (d0 two_m : Nat) (h : OreValid 15 1 d0 two_m) : 14 ≤ two_m := by
  rcases h with ⟨_, hge, hlt⟩
  match d0 with
  | 0 => omega
  | d + 1 => omega

/-- Universal Ore lower bound for `(n, r) = (16, 13)` (`s = 2`): `2m ≥ 16` (`m ≥ 8`) for all `d0`. -/
theorem ore_lb_n16_s2 (d0 two_m : Nat) (h : OreValid 16 2 d0 two_m) : 16 ≤ two_m := by
  rcases h with ⟨_, hge, hlt⟩
  match d0 with
  | 0 => omega
  | d + 1 => omega

/-- Universal Ore lower bound for `(n, r) = (17, 13)` (`s = 3`): `2m ≥ 32` (`m ≥ 16`) for all `d0`. -/
theorem ore_lb_n17_s3 (d0 two_m : Nat) (h : OreValid 17 3 d0 two_m) : 32 ≤ two_m := by
  rcases h with ⟨_, hge, hlt⟩
  match d0 with
  | 0 => omega
  | 1 => omega
  | d + 2 => omega

/-- Universal Ore lower bound for `(n, r) = (18, 13)` (`s = 4`): `2m ≥ 36` (`m ≥ 18`) for all `d0`. -/
theorem ore_lb_n18_s4 (d0 two_m : Nat) (h : OreValid 18 4 d0 two_m) : 36 ≤ two_m := by
  rcases h with ⟨_, hge, hlt⟩
  match d0 with
  | 0 => omega
  | 1 => omega
  | d + 2 => omega

/-- Universal Ore lower bound for `(n, r) = (19, 13)` (`s = 5`): `2m ≥ 54` (`m ≥ 27`) for all `d0`. -/
theorem ore_lb_n19_s5 (d0 two_m : Nat) (h : OreValid 19 5 d0 two_m) : 54 ≤ two_m := by
  rcases h with ⟨_, hge, hlt⟩
  match d0 with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | d + 3 => omega

/-- Universal Ore lower bound for `(n, r) = (20, 13)` (`s = 6`): `2m ≥ 60` (`m ≥ 30`) for all `d0`. -/
theorem ore_lb_n20_s6 (d0 two_m : Nat) (h : OreValid 20 6 d0 two_m) : 60 ≤ two_m := by
  rcases h with ⟨_, hge, hlt⟩
  match d0 with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | d + 3 => omega

/-- Universal Ore lower bound for `(n, r) = (21, 13)` (`s = 7`): `2m ≥ 80` (`m ≥ 40`) for all `d0`. -/
theorem ore_lb_n21_s7 (d0 two_m : Nat) (h : OreValid 21 7 d0 two_m) : 80 ≤ two_m := by
  rcases h with ⟨_, hge, hlt⟩
  match d0 with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | d + 4 => omega

/-- Universal Ore lower bound for `(n, r) = (23, 13)` (`s = 9`): `2m ≥ 110` (`m ≥ 55`) for all `d0`. -/
theorem ore_lb_n23_s9 (d0 two_m : Nat) (h : OreValid 23 9 d0 two_m) : 110 ≤ two_m := by
  rcases h with ⟨_, hge, hlt⟩
  match d0 with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | d + 5 => omega

/-- Universal Ore lower bound for `(n, r) = (24, 13)` (`s = 10`): `2m ≥ 120` (`m ≥ 60`) for all `d0`. -/
theorem ore_lb_n24_s10 (d0 two_m : Nat) (h : OreValid 24 10 d0 two_m) : 120 ≤ two_m := by
  rcases h with ⟨_, hge, hlt⟩
  match d0 with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | d + 5 => omega

/-- Universal minimum-degree pinning at `(n, r) = (22, 13)` (`s = 8`): any complement `H` with
    `m ≤ 49` (`two_m ≤ 98`) necessarily satisfies `δ(H) = 4`. -/
theorem n22_s8_min_degree_eq_four (d0 two_m : Nat)
    (h : OreValid 22 8 d0 two_m) (hm : two_m ≤ 98) : d0 = 4 := by
  rcases h with ⟨_, hge, hlt⟩
  match d0 with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => rfl
  | d + 5 => omega

/-- Two non-adjacent degree-4 vertices in an `s = 8` complement share zero common neighbors. -/
theorem deg4_nonedge_zero_common_neighbors (du dv common : Nat)
    (hu : du = 4) (hv : dv = 4) (hcap : 8 ≤ du + dv - common) : common = 0 := by
  omega

/-- Degree-4 vertex count lower bound on `n = 22` when `m ≤ 48`: `n4 = |V4| ≥ 14`. -/
theorem n22_s8_v4_count_ge_14_of_m_le_48 (n4 two_m : Nat)
    (hn4 : n4 ≤ 22)
    (hsum : 4 * n4 + 5 * (22 - n4) ≤ two_m)
    (hm : two_m ≤ 96) : 14 ≤ n4 := by
  omega

/-- Disjoint `(C_i, S_i)` block-capacity bound on `n = 22`: if each of `k` disjoint blocks
    has `|C_i| + |S_i| ≥ 5`, then `k ≤ 4`, hence `|V4| ≤ 5k ≤ 20` and `2m ≥ 90` (`m ≥ 45`). -/
theorem n22_s8_four_block_and_m45_bound (k sum_cs n4 two_m : Nat)
    (hblocks : 5 * k ≤ sum_cs)
    (hcap : sum_cs ≤ 22)
    (hn4 : n4 ≤ 5 * k)
    (hsum : 4 * n4 + 5 * (22 - n4) ≤ two_m) :
    k ≤ 4 ∧ 90 ≤ two_m := by
  omega

/-- Cancellation law for a vertex `x ∈ S_i` missing a vertex `u ∈ C_i`: all `a_x` neighbors of `x`
    in `C_i` already lie in `C_i \ {u} ⊆ N_H(u)`, so `(4 + a_x + d_out) - (a_x + r_ux) = 4 + d_out - r_ux`. -/
theorem v4_hub_cancellation_law (a_x d_out r_ux : Nat)
    (hr : r_ux ≤ d_out)
    (hcap : 8 ≤ (4 + a_x + d_out) - (a_x + r_ux)) :
    4 + r_ux ≤ d_out := by
  omega

/-! ## Part II: O(1) SWAR UInt32 Bitmask Finite Witness Verification (`decide`) for `n = 21..24` -/

def popcount32 (x0 : UInt32) : Nat :=
  let x1 := x0 - ((x0 >>> 1) &&& (0x55555555 : UInt32))
  let x2 := (x1 &&& (0x33333333 : UInt32)) + ((x1 >>> 2) &&& (0x33333333 : UInt32))
  let x3 := (x2 + (x2 >>> 4)) &&& (0x0F0F0F0F : UInt32)
  let x4 := x3 + (x3 >>> 8)
  let x5 := (x4 + (x4 >>> 16)) &&& (0x0000003F : UInt32)
  x5.toNat

def bit32 (i : Nat) : UInt32 := (1 : UInt32) <<< (UInt32.ofNat i)

def getMask : List UInt32 → Nat → UInt32
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getMask xs k

def verifySimpleGraphMasks (n r expectedTwoEdges : Nat) (g : List UInt32) : Bool :=
  let bound : UInt32 := (1 : UInt32) <<< (UInt32.ofNat n)
  g.length == n &&
  ((List.range n).foldl (fun acc u => acc + popcount32 (getMask g u)) 0 == expectedTwoEdges) &&
  (List.range n).all (fun u =>
    let gu := getMask g u
    gu < bound &&
    ((gu &&& bit32 u) == 0) &&
    (List.range n).all (fun v =>
      let gv := getMask g v
      let uv := (gu &&& bit32 v) != 0
      let vu := (gv &&& bit32 u) != 0
      (uv == vu) &&
      (if u < v && uv then
         let tri := popcount32 (gu &&& gv)
         1 ≤ tri && tri ≤ r - 1
       else true)))

def g21Masks : List UInt32 :=
  [0x1ffff0, 0x1ffff0, 0x1ffff0, 0x1ffff0, 0x1ffe0f, 0x1f6f8f, 0x1fbd8f,
   0x1fda6f, 0x1bf66f, 0x1d9dbf, 0xf3b7f, 0x1976ff, 0x6efdf, 0x15dd7f,
   0x1bb9bf, 0x1d73df, 0x2efff, 0x1d55ff, 0x1ab6ff, 0x6cfff, 0x6ebff]

def g22HubMasks : List UInt32 :=
  [0xfffe0, 0x3fffe0, 0x3fffe0, 0x3fffe0, 0x3fffe0, 0xffc1f, 0x3ffc1f,
   0x3ffc1f, 0x3ffc1f, 0x3ffc1f, 0xf83ff, 0x3f83ff, 0x3f83ff, 0x3f83ff,
   0x3f83ff, 0x7fff, 0x307fff, 0x307fff, 0x307fff, 0x307fff, 0xf7bde, 0xf7bde]

def g22AltMasks : List UInt32 :=
  [0x3f3ff8, 0x3f3ff8, 0x3f3ff8, 0x3cffc7, 0x3cffc7, 0x3cffc7, 0x33fe3f,
   0x33fe3f, 0x33fe3f, 0xff1ff, 0xff1ff, 0xff1ff, 0x254fff, 0x1a8fff,
   0x3f1ff8, 0x3f2ff8, 0x3cdfc7, 0x3cefc7, 0x33de3f, 0x33ee3f, 0xfe1ff, 0xfd1ff]

def g23Masks : List UInt32 :=
  [0x7fffe0, 0x7fffe0, 0x7fffe0, 0x7fffe0, 0x7fffe0, 0x7ff81f, 0x7ff81f,
   0x7ff81f, 0x7ff81f, 0x7ff81f, 0x7ff81f, 0x7e07ff, 0x7e07ff, 0x7e07ff,
   0x7e07ff, 0x7e07ff, 0x7e07ff, 0x1ffff, 0x1ffff, 0x1ffff, 0x1ffff, 0x1ffff, 0x1ffff]

def g24Masks : List UInt32 :=
  [0xffffc0, 0xffffc0, 0xffffc0, 0xffffc0, 0xffffc0, 0xffffc0, 0xfff03f,
   0xfff03f, 0xfff03f, 0xfff03f, 0xfff03f, 0xfff03f, 0xfc0fff, 0xfc0fff,
   0xfc0fff, 0xfc0fff, 0xfc0fff, 0xfc0fff, 0x3ffff, 0x3ffff, 0x3ffff,
   0x3ffff, 0x3ffff, 0x3ffff]

/-- Finite witness verification (`decide`): `G_21` has `170` edges (`2 * 170 = 340`, `e(21, 13) ≥ 171`). -/
theorem finite_witness_n21_g170_ok : verifySimpleGraphMasks 21 13 340 g21Masks = true := by
  decide

/-- Finite witness verification (`decide`): `G_22` (4K5+K2 hub witness) has `182` edges (`e(22, 13) ≥ 183`). -/
theorem finite_witness_n22_g182_hub_ok : verifySimpleGraphMasks 22 13 364 g22HubMasks = true := by
  decide

/-- Finite witness verification (`decide`): `G_22` (V4=3,3,3,3 witness) has `182` edges (`e(22, 13) ≥ 183`). -/
theorem finite_witness_n22_g182_alt_ok : verifySimpleGraphMasks 22 13 364 g22AltMasks = true := by
  decide

/-- Finite witness verification (`decide`): `G_23` has `198` edges (`2 * 198 = 396`, `e(23, 13) ≥ 199`). -/
theorem finite_witness_n23_g198_ok : verifySimpleGraphMasks 23 13 396 g23Masks = true := by
  decide

/-- Finite witness verification (`decide`): `G_24` has `216` edges (`2 * 216 = 432`, `e(24, 13) ≥ 217`). -/
theorem finite_witness_n24_g216_ok : verifySimpleGraphMasks 24 13 432 g24Masks = true := by
  decide

end Erdos600R13ExactAndV4BlockLaw
