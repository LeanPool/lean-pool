/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Dual
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing

/-! Comparison of supporting functionals for comparable displacements at an interior vertex. -/

public section

namespace FPPLattice

open CurvatureVariance

private theorem pow_direct_defect_nonneg (μ : PtNorm 1) (u v : Pt 1) :
    0 ≤ μ.val u + μ.val (v - u) - μ.val v := by
  rw [sub_nonneg]
  simpa only [add_sub_cancel] using map_add_le_add μ.val u (v - u)

/-- In a nested pair, the larger subpath supplies the reference support.
Either displacement can be listed first, provided both are bounded below by the comparison radius.
Across an interior vertex, the reference support is taken at the sum. -/
theorem exists_pow_direct_support_compare (μ : PtNorm 1)
    (hC1 : IsC1HolderOnCircle μ (1 / 4)) :
    ∃ B : ℝ, 0 < B ∧ ∀ (u v : Pt 1) (r E : ℝ), 0 < r → r ≤ ‖u‖ → r ≤ ‖v‖ →
      (μ.val u + μ.val (v - u) - μ.val v ≤ E ∨
       μ.val v + μ.val (u - v) - μ.val u ≤ E ∨ μ.val u + μ.val v - μ.val (u + v) ≤ E) →
      ‖fderiv ℝ (fun z => μ.val z) u - fderiv ℝ (fun z => μ.val z) v‖ ≤
        B * (E / r) ^ (1 / 5 : ℝ) := by
  obtain ⟨C, hC, hdual⟩ :=
    exists_norm_fderiv_sub_le_triangle μ (by norm_num) (by norm_num) hC1
  norm_num at hdual
  refine ⟨2 * C, by positivity, fun u v r E hr hu hv hgap => ?_⟩
  have hu₀ := norm_pos_iff.mp (hr.trans_le hu)
  have hv₀ := norm_pos_iff.mp (hr.trans_le hv)
  let D := fderiv ℝ (fun z => μ.val z)
  have hcmp (x y : Pt 1) (hx : r ≤ ‖x‖) (hy : y ≠ 0)
      (hg : μ.val x + μ.val (y - x) - μ.val y ≤ E) :
      ‖D x - D y‖ ≤ C * (E / r) ^ (1 / 5 : ℝ) := by
    have hg₀ := pow_direct_defect_nonneg μ x y
    have hdiv := div_le_div_of_nonneg_right hg (norm_nonneg x)
    refine (hdual x y (norm_pos_iff.mp (hr.trans_le hx)) hy).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (div_nonneg hg₀ (norm_nonneg x)) (hdiv.trans ?_) (by norm_num)) hC.le)
    exact div_le_div_of_nonneg_left (hg₀.trans hg) hr hx
  have hdouble {F : ℝ} (hF : 0 ≤ F) : C * F ≤ 2 * C * F :=
    mul_le_mul_of_nonneg_right (by linarith only [hC]) hF
  have hpay (hE : 0 ≤ E) : C * (E / r) ^ (1 / 5 : ℝ) ≤
      2 * C * (E / r) ^ (1 / 5 : ℝ) :=
    hdouble (Real.rpow_nonneg (div_nonneg hE hr.le) _)
  rcases hgap with h | h | h
  · exact (hcmp u v hu hv₀ h).trans (hpay ((pow_direct_defect_nonneg μ u v).trans h))
  · rw [norm_sub_rev]
    exact (hcmp v u hv hu₀ h).trans (hpay ((pow_direct_defect_nonneg μ v u).trans h))
  · by_cases hs : u + v = 0
    · have hgu : μ.val u + μ.val v - μ.val (u + v) = μ.val u + μ.val v := by
        rw [hs, map_zero, sub_zero]
      have h' : μ.val u + μ.val (v - u) - μ.val v ≤ E := by
        rw [hgu] at h
        have huv : u = -v := eq_neg_of_add_eq_zero_left hs
        have hμ : μ.val u = μ.val v := by rw [huv, map_neg_eq_map]
        have hl : μ.val (v - u) ≤ μ.val v + μ.val u := by
          simpa only [sub_eq_add_neg, map_neg_eq_map] using map_add_le_add μ.val v (-u)
        linarith only [h, hl, hμ]
      exact (hcmp u v hu hv₀ h').trans (hpay ((pow_direct_defect_nonneg μ u v).trans h'))
    · have h₁ := hcmp u (u + v) hu hs (by rwa [add_sub_cancel_left])
      have h₂ := hcmp v (u + v) hv hs (by rwa [add_sub_cancel_right, add_comm (μ.val v)])
      rw [norm_sub_rev] at h₂
      calc
        ‖D u - D v‖ ≤ ‖D u - D (u + v)‖ + ‖D (u + v) - D v‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := by linarith only [h₁, h₂]

/-- A support gap at a nonzero reference displacement controls the supporting-vector distance
after division by the length of the displacement being tested. -/
theorem exists_pow_direct_support_le_of_gap (μ : PtNorm 1)
    (hC1 : IsC1HolderOnCircle μ (1 / 4)) :
    ∃ B : ℝ, 0 < B ∧ ∀ u v : Pt 1, u ≠ 0 → v ≠ 0 →
      ‖fderiv ℝ (fun z => μ.val z) u - fderiv ℝ (fun z => μ.val z) v‖ ≤
        B * ((μ.val u - fderiv ℝ (fun z => μ.val z) v u) / ‖u‖) ^ (1 / 5 : ℝ) := by
  obtain ⟨B, hB, hdual⟩ :=
    exists_norm_fderiv_sub_le_rpow μ (by norm_num) (by norm_num) hC1
  norm_num at hdual
  refine ⟨B, hB, fun u v hu hv => ?_⟩
  have hu₀ := norm_pos_iff.mpr hu
  have hv₀ := norm_pos_iff.mpr hv
  have hs := hdual (‖u‖⁻¹ • u) (‖v‖⁻¹ • v)
    (norm_smul_inv_norm (𝕜 := ℝ) hu) (norm_smul_inv_norm (𝕜 := ℝ) hv)
  rw [fderiv_smul_eq μ (inv_pos.mpr hu₀), fderiv_smul_eq μ (inv_pos.mpr hv₀),
    map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hu₀.le), map_smul, smul_eq_mul,
    ← mul_sub] at hs
  rw [div_eq_inv_mul]
  simpa only [mul_one, one_div] using hs

/-- A single tolerance on supporting vectors implies the required forward component uniformly
throughout the slope chart. -/
theorem exists_pow_direct_fst_ge_of_support_close (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (hC1 : IsC1HolderOnCircle μ (1 / 4)) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (t : ℝ) (u : Pt 1), |t| ≤ 3 / 2 → u ≠ 0 →
      ‖fderiv ℝ (fun z => μ.val z) u - fderiv ℝ (fun z => μ.val z) (pt2 1 t)‖ ≤ θ →
      ‖u‖ / 3 ≤ u.fst := by
  obtain ⟨θ, hθ, hinv⟩ :=
    exists_norm_sub_le_of_norm_fderiv_sub_le μ hS hC1.1 (by norm_num : 0 < (1 / 6 : ℝ))
  refine ⟨θ, hθ, fun t u ht hu hclose => ?_⟩
  let v := pt2 1 t
  have hvfst : v.fst = 1 := rfl
  have hv : v ≠ 0 := by
    intro hv
    rw [hv] at hvfst
    norm_num at hvfst
  have hu₀ := norm_pos_iff.mpr hu
  have hv₀ := norm_pos_iff.mpr hv
  have hv₂ : ‖v‖ ≤ 2 := by
    rw [apGeom_pt2_norm]
    have ht₂ : t ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := (sq_le_sq).mpr (by simpa only [abs_of_pos (by norm_num : 0
    < (3 / 2 : ℝ))] using ht)
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith only [ht₂]⟩
  have hnorm := hinv (‖u‖⁻¹ • u) (‖v‖⁻¹ • v)
    (norm_smul_inv_norm (𝕜 := ℝ) hu) (norm_smul_inv_norm (𝕜 := ℝ) hv) (by
      rw [fderiv_smul_eq μ (inv_pos.mpr hu₀), fderiv_smul_eq μ (inv_pos.mpr hv₀)]
      exact hclose)
  have hc := (stripCompare_abs_fst_le_norm (‖u‖⁻¹ • u - ‖v‖⁻¹ • v)).trans hnorm
  change |‖u‖⁻¹ * u.fst - ‖v‖⁻¹ * v.fst| ≤ 1 / 6 at hc
  rw [hvfst, mul_one, ← div_eq_inv_mul] at hc
  have hb : (1 / 2 : ℝ) ≤ ‖v‖⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le hv₀ hv₂
  have hu' : (1 / 3 : ℝ) ≤ u.fst / ‖u‖ := by linarith only [(abs_le.mp hc).1, hb]
  linarith only [(le_div_iff₀ hu₀).mp hu']

end FPPLattice
