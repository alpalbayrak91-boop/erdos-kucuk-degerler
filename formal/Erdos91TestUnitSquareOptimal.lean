import FormalConjecturesForMathlib.Geometry.Metric
import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Finset EuclideanGeometry Filter

namespace Erdos91

noncomputable def IsOptimal (A : Finset ℝ²) (n : ℕ) : Prop :=
  A.card = n ∧ distinctDistances A = minimalDistinctDistances ℝ² n

noncomputable def unitSquare : Finset ℝ² := {!₂[0, 0], !₂[0, 1], !₂[1, 0], !₂[1, 1]}

private lemma eucl_dist_eq_of_sq {x y : ℝ²} {r : ℝ} (hr : 0 ≤ r) (h : dist x y ^ 2 = r ^ 2) :
    dist x y = r := by
  nlinarith [dist_nonneg (x := x) (y := y), sq_nonneg (dist x y - r), sq_nonneg (dist x y + r)]

private lemma unitSquare_card : unitSquare.card = 4 := by
  simp [unitSquare, Finset.mem_insert, Finset.mem_singleton]

private lemma unitSquare_distinctDistances : distinctDistances unitSquare = 2 := by
  unfold distinctDistances distanceSet unitSquare
  have hd01 : dist (!₂[(0 : ℝ), 0]) (!₂[(0 : ℝ), 1]) = 1 :=
    eucl_dist_eq_of_sq (by norm_num) <| by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq]
  have hd02 : dist (!₂[(0 : ℝ), 0]) (!₂[(1 : ℝ), 0]) = 1 :=
    eucl_dist_eq_of_sq (by norm_num) <| by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq]
  have hd03 : dist (!₂[(0 : ℝ), 0]) (!₂[(1 : ℝ), 1]) = Real.sqrt 2 :=
    eucl_dist_eq_of_sq (Real.sqrt_nonneg 2) <| by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]; simp [Real.dist_eq]; norm_num
  have hd12 : dist (!₂[(0 : ℝ), 1]) (!₂[(1 : ℝ), 0]) = Real.sqrt 2 :=
    eucl_dist_eq_of_sq (Real.sqrt_nonneg 2) <| by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]; simp [Real.dist_eq]; norm_num
  have hd13 : dist (!₂[(0 : ℝ), 1]) (!₂[(1 : ℝ), 1]) = 1 :=
    eucl_dist_eq_of_sq (by norm_num) <| by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq]
  have hd23 : dist (!₂[(1 : ℝ), 0]) (!₂[(1 : ℝ), 1]) = 1 :=
    eucl_dist_eq_of_sq (by norm_num) <| by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq]
  suffices h : ({!₂[(0 : ℝ), 0], !₂[(0 : ℝ), 1], !₂[(1 : ℝ), 0], !₂[(1 : ℝ), 1]} :
      Finset ℝ²).offDiag.image (fun (pair : ℝ² × ℝ²) => dist pair.1 pair.2) = {1, Real.sqrt 2} by
    rw [h, Finset.card_pair]
    intro h12
    have : (1 : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := by rw [h12]
    rw [Real.sq_sqrt (by norm_num)] at this
    norm_num at this
  ext d
  simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact Or.inl hd01
    · exact Or.inl hd02
    · exact Or.inr hd03
    · rw [dist_comm]; exact Or.inl hd01
    · exact (hab rfl).elim
    · exact Or.inr hd12
    · exact Or.inl hd13
    · rw [dist_comm]; exact Or.inl hd02
    · rw [dist_comm]; exact Or.inr hd12
    · exact (hab rfl).elim
    · exact Or.inl hd23
    · rw [dist_comm]; exact Or.inr hd03
    · rw [dist_comm]; exact Or.inl hd13
    · rw [dist_comm]; exact Or.inl hd23
    · exact (hab rfl).elim
  · rintro (rfl | rfl)
    · refine ⟨!₂[0, 0], !₂[0, 1], ⟨Or.inl rfl, Or.inr (Or.inl rfl), ?_⟩, hd01⟩
      intro h; have := congrArg (fun x : ℝ² => x 1) h; norm_num at this
    · refine ⟨!₂[0, 0], !₂[1, 1], ⟨Or.inl rfl, Or.inr (Or.inr (Or.inr rfl)), ?_⟩, hd03⟩
      intro h; have := congrArg (fun x : ℝ² => x 0) h; norm_num at this

private lemma not_four_equidistant_r2 (a b c d : ℝ²) (r : ℝ)
    (hab_ne : a ≠ b)
    (hab : dist a b = r) (hac : dist a c = r) (had : dist a d = r)
    (hbc : dist b c = r) (hbd : dist b d = r) (hcd : dist c d = r) : False := by
  have hr_pos : 0 < r := by
    rw [← hab]
    exact dist_pos.mpr hab_ne
  have hsq : ∀ x y : ℝ², dist x y = r → (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = r ^ 2 := by
    intro x y h
    rw [← h, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [Real.dist_eq, sq_abs]
  have h_ab := hsq a b hab
  have h_ac := hsq a c hac
  have h_ad := hsq a d had
  have h_bc := hsq b c hbc
  have h_bd := hsq b d hbd
  have h_cd := hsq c d hcd
  set u0 : ℝ := b 0 - a 0
  set u1 : ℝ := b 1 - a 1
  set v0 : ℝ := c 0 - a 0
  set v1 : ℝ := c 1 - a 1
  set w0 : ℝ := d 0 - a 0
  set w1 : ℝ := d 1 - a 1
  have hu : u0 ^ 2 + u1 ^ 2 = r ^ 2 := by dsimp [u0, u1]; linarith
  have hv : v0 ^ 2 + v1 ^ 2 = r ^ 2 := by dsimp [v0, v1]; linarith
  have hw : w0 ^ 2 + w1 ^ 2 = r ^ 2 := by dsimp [w0, w1]; linarith
  have huv : (u0 - v0) ^ 2 + (u1 - v1) ^ 2 = r ^ 2 := by dsimp [u0, u1, v0, v1]; linarith
  have huw : (u0 - w0) ^ 2 + (u1 - w1) ^ 2 = r ^ 2 := by dsimp [u0, u1, w0, w1]; linarith
  have hvw : (v0 - w0) ^ 2 + (v1 - w1) ^ 2 = r ^ 2 := by dsimp [v0, v1, w0, w1]; linarith
  have h_dot_uv : 2 * (u0 * v0 + u1 * v1) = r ^ 2 := by linarith
  have h_dot_uw : 2 * (u0 * w0 + u1 * w1) = r ^ 2 := by linarith
  have h_dot_vw : 2 * (v0 * w0 + v1 * w1) = r ^ 2 := by linarith
  have h_gram_det :
      4 * (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) * (w0 ^ 2 + w1 ^ 2) +
      (2 * (u0 * v0 + u1 * v1)) * (2 * (v0 * w0 + v1 * w1)) * (2 * (u0 * w0 + u1 * w1)) -
      (u0 ^ 2 + u1 ^ 2) * (2 * (v0 * w0 + v1 * w1)) ^ 2 -
      (v0 ^ 2 + v1 ^ 2) * (2 * (u0 * w0 + u1 * w1)) ^ 2 -
      (w0 ^ 2 + w1 ^ 2) * (2 * (u0 * v0 + u1 * v1)) ^ 2 = 0 := by ring
  rw [hu, hv, hw, h_dot_uv, h_dot_uw, h_dot_vw] at h_gram_det
  have hr6 : 2 * (r ^ 2) ^ 3 = 0 := by linarith
  have hr_pos6 : 0 < 2 * (r ^ 2) ^ 3 := by positivity
  linarith

private lemma two_le_distinctDistances_of_card_four {points : Finset ℝ²} (hcard : points.card = 4) :
    2 ≤ distinctDistances points := by
  unfold distinctDistances distanceSet
  have hoff_pos : 0 < points.offDiag.card := by
    rw [Finset.offDiag_card, hcard]; norm_num
  have himg_pos : 0 < (points.offDiag.image fun (pair : ℝ² × ℝ²) => dist pair.1 pair.2).card :=
    Finset.card_pos.mpr ((Finset.card_pos.mp hoff_pos).image _)
  by_contra hlt
  have hcard1 : (points.offDiag.image fun (pair : ℝ² × ℝ²) => dist pair.1 pair.2).card = 1 := by
    omega
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard1
  have h_all_r : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → dist x y = r := by
    intro x hx y hy hxy
    have hmem : dist x y ∈ (points.offDiag.image fun (pair : ℝ² × ℝ²) => dist pair.1 pair.2) :=
      Finset.mem_image.mpr ⟨⟨x, y⟩, Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
    rw [hr_eq, Finset.mem_singleton] at hmem
    exact hmem
  obtain ⟨a, s3, ha_not, rfl, hs3_card⟩ : ∃ a s3, a ∉ s3 ∧ insert a s3 = points ∧ s3.card = 3 := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < points.card)
    refine ⟨a, points.erase a, Finset.notMem_erase a points, Finset.insert_erase ha, ?_⟩
    rw [Finset.card_erase_of_mem ha, hcard]
  obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.mp hs3_card
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_not
  rcases ha_not with ⟨hab, hac, had⟩
  have ha_in : a ∈ ({a, b, c, d} : Finset ℝ²) := by simp
  have hb_in : b ∈ ({a, b, c, d} : Finset ℝ²) := by simp
  have hc_in : c ∈ ({a, b, c, d} : Finset ℝ²) := by simp
  have hd_in : d ∈ ({a, b, c, d} : Finset ℝ²) := by simp
  exact not_four_equidistant_r2 a b c d r hab
    (h_all_r a ha_in b hb_in hab)
    (h_all_r a ha_in c hc_in hac)
    (h_all_r a ha_in d hd_in had)
    (h_all_r b hb_in c hc_in hbc)
    (h_all_r b hb_in d hd_in hbd)
    (h_all_r c hc_in d hd_in hcd)

lemma erdos_91.test.unitSquare_optimal : IsOptimal unitSquare 4 := by
  have hcard : unitSquare.card = 4 := unitSquare_card
  have hdist : distinctDistances unitSquare = 2 := unitSquare_distinctDistances
  have hmin : minimalDistinctDistances ℝ² 4 = 2 := by
    unfold minimalDistinctDistances
    apply le_antisymm
    · exact Nat.sInf_le ⟨unitSquare, hcard, hdist⟩
    · apply le_csInf
      · exact ⟨2, unitSquare, hcard, hdist⟩
      · rintro d ⟨points, hcard', rfl⟩
        exact two_le_distinctDistances_of_card_four hcard'
  exact ⟨hcard, by rw [hdist, hmin]⟩

end Erdos91
