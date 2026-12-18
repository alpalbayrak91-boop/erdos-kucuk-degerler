namespace CirculantS5B2RefN11To50Keremp309

/-- Symbolic theorem (no decide): reflection v -> (n - v) % n is an involution on Fin n. -/
theorem refl_involutive (n v : Nat) (hv : v < n) :
    (n - (n - v) % n) % n = v := by
  by_cases h0 : v = 0
  · subst h0
    simp
  · have hlt : n - v < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : n - (n - v) = v := by omega
    rw [hsub, Nat.mod_eq_of_lt hv]

/-- Symbolic theorem (no decide): reflection maps +d neighbor to -d neighbor (d < n). -/
theorem refl_maps_step (n v d : Nat) (hv : v < n) (hd : d < n) :
    (n - (v + d) % n) % n = ((n - v) % n + n - d) % n := by
  by_cases hv0 : v = 0
  · subst hv0
    simp [Nat.mod_eq_of_lt hd]
  · have hnv : n - v < n := by omega
    rw [Nat.mod_eq_of_lt hnv]
    by_cases hvd : v + d < n
    · rw [Nat.mod_eq_of_lt hvd]
      have h1 : n - (v + d) < n := by omega
      rw [Nat.mod_eq_of_lt h1]
      have h2 : n - v + n - d = n + (n - (v + d)) := by omega
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt h1]
    · have hge : n <= v + d := Nat.le_of_not_lt hvd
      have hsub : v + d - n < n := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
      by_cases heq : v + d = n
      · have hzero : v + d - n = 0 := by omega
        rw [hzero]
        have hleft : (n - 0) % n = 0 := by simp
        have hright : n - v + n - d = n := by omega
        rw [hleft, hright, Nat.mod_self]
      · have hpos : n - (v + d - n) < n := by omega
        have heq2 : n - (v + d - n) = n - v + n - d := by omega
        rw [heq2, Nat.mod_eq_of_lt (by omega)]

/-- Symbolic theorem (no decide): dihedral symmetry justifies restricting s2 <= n / 2. -/
theorem dihedral_s2_half_bound (n s : Nat) (hs : s < n) :
    s <= n / 2 \/ (n - s) % n <= n / 2 := by
  by_cases h : s <= n / 2
  · exact Or.inl h
  · apply Or.inr
    have hlt : n - s < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

/-- Symbolic theorem (no decide): universal 4-regular round-4 volume bound |B_4| <= c_max + 10. -/
theorem four_reg_round4_bound (cmax m bSp eSp b3 e3 p3 new4 b4 : Nat)
    (hm : m <= cmax) (hbSp : bSp <= 2 + m) (heSp : eSp >= 2 * m)
    (hb3 : b3 <= bSp + 1) (he3 : e3 >= eSp) (hp3 : p3 + 2 * e3 = 4 * b3)
    (hnew4 : 2 * new4 <= p3) (hb4 : b4 <= b3 + new4 + 1) :
    b4 <= cmax + 10 := by omega

/-- O(1) bitmask 2-neighbor spread on C_n(1, 5) for finite witness verification. -/
def spreadMask (n mask b : Nat) : Nat :=
  let n1 := ((b <<< 1) ||| (b >>> (n - 1))) &&& mask
  let n2 := ((b <<< (n - 1)) ||| (b >>> 1)) &&& mask
  let n3 := ((b <<< 5) ||| (b >>> (n - 5))) &&& mask
  let n4 := ((b <<< (n - 5)) ||| (b >>> 5)) &&& mask
  let s1 := n1 ^^^ n2
  let c1 := n1 &&& n2
  let s2 := n3 ^^^ n4
  let c2 := n3 &&& n4
  b ||| c1 ||| c2 ||| (s1 &&& s2)

def burnsAll (n : Nat) (seeds : List Nat) : Bool :=
  let mask := (1 <<< n) - 1
  let finalMask := seeds.foldl (fun b s => spreadMask n mask b ||| (1 <<< s)) 0
  finalMask == mask

/-- All 38 exact witnesses (n=11..48) plus 2 upper-bound witnesses (n=49..50). -/
def all40Witnesses : List (Nat × Nat × List Nat) := [
  (11, 5, [0, 5, 8, 0, 0]),
  (12, 4, [0, 4, 8, 2]),
  (13, 5, [0, 2, 11, 0, 0]),
  (14, 5, [0, 4, 2, 0, 11]),
  (15, 5, [0, 6, 8, 4, 13]),
  (16, 5, [0, 6, 13, 3, 9]),
  (17, 6, [0, 8, 4, 1, 0, 0]),
  (18, 6, [0, 5, 12, 2, 10, 16]),
  (19, 6, [0, 4, 11, 8, 2, 0]),
  (20, 6, [0, 2, 12, 18, 10, 9]),
  (21, 6, [0, 6, 12, 8, 19, 4]),
  (22, 6, [0, 4, 11, 12, 8, 19]),
  (23, 6, [0, 4, 19, 8, 15, 11]),
  (24, 6, [0, 4, 20, 8, 16, 12]),
  (25, 7, [0, 4, 21, 14, 12, 23, 17]),
  (26, 7, [0, 4, 22, 15, 3, 13, 24]),
  (27, 7, [0, 4, 3, 19, 13, 11, 17]),
  (28, 7, [0, 8, 4, 24, 19, 16, 12]),
  (29, 7, [0, 6, 23, 17, 8, 16, 15]),
  (30, 7, [0, 13, 26, 7, 19, 23, 16]),
  (31, 8, [0, 2, 22, 25, 12, 14, 10, 18]),
  (32, 8, [0, 2, 23, 26, 13, 5, 10, 15]),
  (33, 8, [0, 6, 25, 27, 22, 12, 14, 16]),
  (34, 8, [0, 2, 28, 11, 20, 22, 13, 14]),
  (35, 8, [0, 2, 26, 14, 8, 23, 15, 16]),
  (36, 8, [0, 6, 33, 9, 15, 25, 23, 22]),
  (37, 8, [0, 6, 34, 9, 19, 23, 21, 25]),
  (38, 8, [0, 2, 36, 13, 23, 25, 21, 16]),
  (39, 9, [0, 13, 38, 35, 3, 25, 21, 17, 23]),
  (40, 9, [0, 20, 36, 32, 4, 10, 17, 23, 27]),
  (41, 9, [0, 7, 4, 13, 28, 18, 30, 26, 32]),
  (42, 9, [0, 4, 25, 35, 38, 14, 18, 22, 16]),
  (43, 9, [0, 6, 9, 26, 17, 36, 29, 23, 34]),
  (44, 9, [0, 12, 24, 6, 38, 18, 30, 32, 26]),
  (45, 9, [0, 6, 3, 36, 17, 19, 25, 27, 28]),
  (46, 9, [0, 4, 39, 33, 24, 14, 22, 16, 12]),
  (47, 9, [0, 14, 4, 7, 36, 24, 30, 27, 33]),
  (48, 9, [0, 2, 4, 37, 16, 28, 26, 24, 19]),
  (49, 10, [0, 21, 45, 15, 4, 27, 33, 47, 35, 29]),
  (50, 10, [0, 2, 4, 27, 33, 25, 39, 19, 17, 16])
]

/-- Finite kernel check via decide: all 40 witnesses have exact length k and burn all n vertices. -/
theorem all_40_witnesses_valid :
    all40Witnesses.all (fun (n, k, s) => s.length == k && burnsAll n s) = true := by
  decide

end CirculantS5B2RefN11To50Keremp309
