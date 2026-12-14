/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Root.Window
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Tactic.Linarith

/-! Scale comparisons for the rooted chord windows. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice
open scoped NNReal ENNReal

theorem profileRoot_window_scale_comparison (μ : PtNorm 1) (t : ℝ)
    (hg : ∀ r s : ℝ, 1 ≤ r → r ≤ s → scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t)
    {r l v : ℝ} (hr : 1 ≤ r) (hl : r ≤ l) (hl' : l ≤ 2 * r) (hv : v = r ∨ v = 2 * r) :
    scaleW μ l t ≤ 2 * scaleW μ v t ∧ scaleR μ v t ≤ 2 * scaleR μ l t := by
  have hr₀ := zero_lt_one.trans_le hr
  have hQ : 0 < scaleR μ r t := (FPPLattice.Provider.scaleR_spec μ hr₀ t).1
  have hQl : 0 < scaleR μ l t := (FPPLattice.Provider.scaleR_spec μ (hr₀.trans_le hl) t).1
  have hmono := scaleR_mono μ hr₀ hl t
  have hmono' := scaleR_mono μ (hr₀.trans_le hl) hl' t
  have h (s : ℝ) (hrs : r ≤ s) (hs : s ≤ 2 * r) :
      scaleR μ s t ≤ Real.sqrt 2 * scaleR μ r t := by
    refine (hg r s hr hrs).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hQ.le)
    exact (div_le_iff₀ hr₀).2 hs
  rcases hv with rfl | rfl
  · refine ⟨?_, hmono.trans (le_mul_of_one_le_left hQl.le (by norm_num))⟩
    have hh := pow_le_pow_left₀ hQl.le (h l hl hl') 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hh
    exact hh
  · refine ⟨(pow_le_pow_left₀ hQl.le hmono' 2).trans ?_, ?_⟩
    · exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
    · apply (h (2 * r) (by linarith) le_rfl).trans
      have hh : Real.sqrt (2 : ℝ) ≤ 2 := by
        simp
      exact mul_le_mul hh hmono hQ.le (by norm_num)

theorem profileRoot_windowError_le (μ : PtNorm 1) (t : ℝ) {l v C b δ k z : ℝ}
    (hv : 0 < v) (hC : 0 < C) (hb : 1 ≤ b) (hz₀ : 1 ≤ z) (hz : z ≤ b ^ δ)
    (hscaleW : scaleW μ l t ≤ 2 * scaleW μ v t)
    (hscaleR : scaleR μ v t ≤ 2 * scaleR μ l t)
    (herr : 2 * C * (b ^ δ + Real.log (2 + 20 * b)) ^ C ≤ k)
    (x y : Vertex 1) (hxy : |lineOffset t 0 x| + |lineOffset t 0 y| ≤ 6 * b * scaleW μ l t) :
    profileRootWindowError μ t v C z x y ≤ k * scaleR μ l t := by
  have hQ := (FPPLattice.Provider.scaleR_spec μ hv t).1
  have hQl : 0 < scaleR μ l t := by linarith only [hQ, hscaleR]
  have hW := scaleW_pos μ hv t
  have hp : 2 ≤ profileH μ t 0 v x y := by
    exact le_add_of_nonneg_right (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hW.le)
  have hh : profileH μ t 0 v x y ≤ 2 + 20 * b := by
    unfold profileH
    apply add_le_add_right
    apply (div_le_iff₀ hW).2
    have h := mul_le_mul_of_nonneg_left hscaleW (show 0 ≤ 6 * b by positivity)
    have h' := mul_nonneg (show 0 ≤ b by linarith) hW.le
    nlinarith only [hxy, h, h']
  have hlog := Real.log_le_log (show 0 < profileH μ t 0 v x y by linarith) hh
  have hZ : 0 ≤ z + Real.log (profileH μ t 0 v x y) :=
    add_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have hpow := Real.rpow_le_rpow hZ (add_le_add hz hlog) hC.le
  have hnon := mul_nonneg hC.le (Real.rpow_nonneg (hZ.trans (add_le_add hz hlog)) C)
  calc
    _ ≤ C * (b ^ δ + Real.log (2 + 20 * b)) ^ C * (2 * scaleR μ l t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hscaleR hQ.le hnon
    _ = (2 * C * (b ^ δ + Real.log (2 + 20 * b)) ^ C) * scaleR μ l t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right herr hQl.le

end FPPCurvature
