namespace AltFifo2N9GcqrvgKmFamily

theorem gcqrvg_pair_gap_exact :
    239 * 11 - 41 * 64 = 5 ∧
    239 * 11 > 41 * 64 ∧
    239 > 215 := by
  decide

theorem km_trap_family_positive_gap (m : Nat) (hm : m >= 3) :
    let km : Int := 2 * (m : Int) + 6
    let s1 : Int := 239 * km
    let s0 : Int := 239 * km - 5 * (m : Int) + 10
    704 * (s1 - s0) = 3520 * ((m : Int) - 2) /\ (s1 - s0) > 0 := by
  dsimp only
  omega

theorem km_trap_family_strict_monotone (m1 m2 : Nat) (_hm1 : m1 >= 3) (h12 : m1 < m2) :
    (3520 * ((m2 : Int) - 2)) - (3520 * ((m1 : Int) - 2)) = 3520 * ((m2 : Int) - (m1 : Int)) /\ (3520 * ((m2 : Int) - 2)) > (3520 * ((m1 : Int) - 2)) := by
  omega

theorem gcqrvg_base_matches_m3 :
    let km3 : Int := 2 * (3 : Int) + 6
    km3 = 12 /\ 239 * 11 - 41 * 64 = 5 := by
  dsimp only
  omega

#print axioms gcqrvg_pair_gap_exact
#print axioms km_trap_family_positive_gap
#print axioms km_trap_family_strict_monotone
#print axioms gcqrvg_base_matches_m3

end AltFifo2N9GcqrvgKmFamily
