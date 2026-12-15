/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Testing the lattice scale equation

The ratio of the two sides at a positive candidate is nondecreasing by convexity
of the second difference at zero. Uniqueness of the positive root handles equality.
-/

public section

namespace FPPLattice

open CurvatureVariance

private theorem int_secondDiff_div_mono (μ : PtNorm 1) (t : ℝ) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) : secondDiff μ t u / u ≤ secondDiff μ t v / v := by
  have hv := hu.trans_le huv
  have hfactor : 1 ≤ v / u := (le_div_iff₀ hu).2 (by simpa only [one_mul] using huv)
  have h := secondDiff_div_le μ t hv.le hfactor
  rw [div_div_cancel₀ hv.ne', div_div_eq_mul_div] at h
  apply (div_le_iff₀ hu).2
  calc
    secondDiff μ t u ≤ secondDiff μ t v * u / v := h
    _ = secondDiff μ t v / v * u := by ring

private theorem int_scaleR_ratio_mono (μ : PtNorm 1) {s x y : ℝ} (hs : 0 < s)
    (t : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    s * secondDiff μ t (x ^ 2 / s) / x ≤ s * secondDiff μ t (y ^ 2 / s) / y := by
  have factor (z : ℝ) (hz : 0 < z) :
      s * secondDiff μ t (z ^ 2 / s) / z = z * (secondDiff μ t (z ^ 2 / s) / (z ^ 2 / s)) := by
    field_simp [hs.ne', hz.ne']
  rw [factor x hx, factor y (hx.trans_le hxy)]
  have huv := div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.le hxy 2) hs.le
  exact mul_le_mul hxy (int_secondDiff_div_mono μ t (div_pos (pow_pos hx _) hs) huv)
    (div_nonneg (secondDiff_nonneg μ t _) (div_nonneg (sq_nonneg _) hs.le)) (hx.le.trans hxy)

theorem int_le_scaleR_of_mul_secondDiff_le (μ : PtNorm 1) {s R : ℝ} (hs : 0 < s)
    (t : ℝ) (hR : 0 < R) (h : s * secondDiff μ t (R ^ 2 / s) ≤ R) : R ≤ scaleR μ s t := by
  by_contra! hlt
  obtain ⟨hpos, heq⟩ := Provider.scaleR_spec μ hs t
  have hratio := int_scaleR_ratio_mono μ hs t hpos hlt.le
  rw [heq, div_self hpos.ne'] at hratio
  have hge := (le_div_iff₀ hR).1 hratio
  rw [one_mul] at hge
  exact hlt.ne (Provider.scaleR_unique μ hs t R hR (le_antisymm h hge)).symm

theorem int_scaleR_le_of_le_mul_secondDiff (μ : PtNorm 1) {s R : ℝ} (hs : 0 < s)
    (t : ℝ) (hR : 0 < R) (h : R ≤ s * secondDiff μ t (R ^ 2 / s)) : scaleR μ s t ≤ R := by
  by_contra! hlt
  obtain ⟨hpos, heq⟩ := Provider.scaleR_spec μ hs t
  have hratio := int_scaleR_ratio_mono μ hs t hR hlt.le
  rw [heq, div_self hpos.ne'] at hratio
  have hle := (div_le_iff₀ hR).1 hratio
  rw [one_mul] at hle
  exact hlt.ne (Provider.scaleR_unique μ hs t R hR (le_antisymm hle h))

end FPPLattice

end
