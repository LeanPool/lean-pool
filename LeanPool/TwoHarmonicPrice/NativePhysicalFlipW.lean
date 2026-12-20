/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import LeanPool.TwoHarmonicPrice.NativePhysicalOpposite

/-! # Native Physical Flip W -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells
open _root_.C201.AppendixB.Path
open scoped unitInterval

namespace Actual

open scoped ProbabilityTheory
/-- Reverses and rebases the noise up to a fixed time, then appends its future increments. -/
def flipW (t : ℝ≥0) (w : Noise) : Noise :=
  ⟨⟨fun u => w.1 (t - u) - w.1 t + (w.1 (max t u) - w.1 t), by fun_prop⟩, by simp⟩
theorem fw (w : Noise) {s t : ℝ≥0} (h : s ≤ t) : (flipW t w).1 s = w.1 (t - s) - w.1 t := by
  simp [flipW, max_eq_left h]

theorem fw_cont : Continuous (Function.uncurry flipW) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [ContinuousMap.coe_mk]
  fun_prop

theorem gaussian_flip (u : ℝ≥0) : IsPreBrownianReal (fun t w => (flipW u w).1 t) W := by
  have H := nativeScalarBrownianPathLaw_isPreBrownian
  have g := H.isGaussianProcess
  have L (s) := (g.hasGaussianLaw_eval s).memLp_two
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun t => ?_) (fun s t st => ?_)
  · exact
      g.of_isGaussianProcess fun t =>
        ⟨{u, u - t, max u t},
          { toFun
              x :=
              x ⟨u - t, by simp⟩ - x ⟨u, by simp⟩ + (x ⟨max u t, by simp⟩ - x ⟨u, by simp⟩)
            map_add' x y := by simp; abel
            map_smul' c x := by simp; ring }, by intro; rfl⟩
  · simp only [flipW, ContinuousMap.coe_mk, W]
    rw [integral_add, integral_sub, integral_sub, H.integral_eval, H.integral_eval,
      H.integral_eval]
    all_goals
      first
      | simp
      | exact (g.hasGaussianLaw_eval _).integrable
      | exact (g.hasGaussianLaw_eval _).integrable.sub (g.hasGaussianLaw_eval _).integrable
  · simp only [flipW, ContinuousMap.coe_mk, W]
    simp only [← Pi.add_def]
    rw [covariance_add_left, covariance_add_right, covariance_add_right]
    · have e (a b) :
        cov[fun w : Noise => w.1 a - w.1 u, fun w => w.1 b - w.1 u;
            nativeScalarBrownianPathLaw] =
          ((min a b : ℝ≥0) : ℝ) - min a u - (min u b - (u : ℝ)) := by
        rw [covariance_fun_sub_left, covariance_fun_sub_right, covariance_fun_sub_right,
          H.covariance_eval, H.covariance_eval, H.covariance_eval, H.covariance_eval,
          min_self]
        all_goals
          first
          | exact L _
          | exact (L _).sub (L _)
      rw [e, e, e, e]
      simp only [NNReal.coe_min, NNReal.coe_max, NNReal.coe_sub_def]
      have h := NNReal.coe_le_coe.mpr st
      have h₀ := s.coe_nonneg
      have h₁ := u.coe_nonneg
      grind
    all_goals
      first
      | exact (L _).sub (L _)
      | exact ((L _).sub (L _)).add ((L _).sub (L _))

theorem preserves_W (u : ℝ≥0) : MeasurePreserving (flipW u) W W := by
  have h : Measurable (flipW u) :=
    (fw_cont.comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨h, map_scalarBrownianPathEvaluations_injective ?_⟩
  rw [Measure.map_map measurable_scalarBrownianPathEvaluations h]
  apply
    (map_eq_iff_forall_finset_map_restrict_eq
        (measurable_scalarBrownianPathEvaluations.comp h).aemeasurable
        measurable_scalarBrownianPathEvaluations.aemeasurable).mpr
  intro J
  exact
    ((gaussian_flip u).hasLaw J).map_eq.trans
      (nativeScalarBrownianPathLaw_isPreBrownian.hasLaw J).map_eq.symm

end Actual
end C201.AppendixB.Selector.Common.Restart
