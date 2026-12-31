/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Pt2
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart

/-! Coordinate reflection and homogeneity for the planar slope cost (pl:246, 3317–3320). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem timeConstant_pt2_neg_left (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (a b : ℝ) :
    μ.val (pt2 (-a) b) = μ.val (pt2 a b) := by
  have hpt : pt2 (-a) b = -(pt2 a (-b)) := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · rfl
    · apply PiLp.ext
      intro i
      change b = -(-b)
      rw [neg_neg]
  rw [hpt, map_neg_eq_map]
  exact (timeConstant_refl F P hP μ hμ a b).symm

theorem timeConstant_pt2_abs (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (a b : ℝ) :
    μ.val (pt2 a b) = μ.val (pt2 |a| |b|) := by
  calc
    μ.val (pt2 a b) = μ.val (pt2 |a| b) := by
      rcases abs_choice a with ha | ha
      · rw [ha]
      · rw [ha, timeConstant_pt2_neg_left F P hP μ hμ a b]
    _ = μ.val (pt2 |a| |b|) := by
      rcases abs_choice b with hb | hb
      · rw [hb]
      · rw [hb]
        exact timeConstant_refl F P hP μ hμ |a| b

theorem timeConstant_pt2_eq_mul_slopeCost (μ : PtNorm 1) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    μ.val (pt2 a b) = a * slopeCost μ (b / a) := by
  have hpt : a • pt2 1 (b / a) = pt2 a b := by
    rw [apGeom_pt2_smul, mul_one, mul_div_cancel₀ _ ha.ne']
  rw [← hpt, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ha, slopeCost]

theorem slopeCost_neg (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t : ℝ) :
    slopeCost μ (-t) = slopeCost μ t :=
  (timeConstant_refl F P hP μ hμ 1 t).symm

theorem slopeCost_eq_abs_mul_slopeCost_inv (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {t : ℝ} (ht : t ≠ 0) :
    slopeCost μ t = |t| * slopeCost μ (1 / |t|) := by
  calc
    slopeCost μ t = μ.val (pt2 1 |t|) := by
      simpa only [slopeCost, abs_one] using timeConstant_pt2_abs F P hP μ hμ 1 t
    _ = μ.val (pt2 |t| 1) := timeConstant_swap F P hP μ hμ 1 |t|
    _ = |t| * slopeCost μ (1 / |t|) := timeConstant_pt2_eq_mul_slopeCost μ (abs_pos.mpr ht) 1

end FPPCurvature
