namespace Erdos272H1H3

theorem h1_core_outer_slack_identity
    (b_core b_out pi_occ pi_non_occ n_top n_bdry a1 : Nat)
    (htop : n_top ≤ 1)
    (hbdry : n_bdry ≤ b_core)
    (ha1 : a1 ≤ b_out) :
    (1 + (b_core + b_out) + (pi_occ + pi_non_occ)) - (n_top + n_bdry + pi_occ + a1) =
      (1 - n_top) + (b_core - n_bdry) + (b_out - a1) + pi_non_occ := by
  omega

theorem h1_star_star_of_k_occ_le_core_vacant
    (b_core b_out pi_occ pi_non_occ n_top n_bdry a1 k_occ k_non_occ : Nat)
    (htop : n_top ≤ 1)
    (hbdry : n_bdry ≤ b_core)
    (ha1 : a1 ≤ b_out)
    (hk_occ : k_occ ≤ (1 - n_top) + (b_core - n_bdry))
    (hk_non : k_non_occ ≤ pi_non_occ) :
    (n_top + n_bdry + pi_occ + a1) + (k_occ + k_non_occ) ≤
      1 + (b_core + b_out) + (pi_occ + pi_non_occ) := by
  omega

theorem h3_counterexample_rigid_threshold
    (N a c_u p_card : Nat)
    (h_factA : p_card + c_u + 1 = N)
    (h_counter : c_u + 2 ≤ a)
    (ha_half : 2 * a ≤ N) :
    N / 2 + 1 ≤ p_card := by
  omega

end Erdos272H1H3
