/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.Rescale
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.Covariance
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.CovariancePrimitive
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.IntervalFunction

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Mollifier.RealAux
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Even real mollifiers and oriented interval tests

General real mollifiers and spatial tests for the labels [BI-3.1] and [BI-7.1].
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis

namespace RealMollifier

variable (φ : RealMollifier)

/-- A real mollifier has compact support; [BI-3.1]. -/
theorem compactSupport : HasCompactSupport φ.toFun :=
  isCompact_Icc.of_isClosed_subset isClosed_closure φ.support_subset

/-- Positive rescaling preserves continuity of a mollifier; [BI-3.1]. -/
theorem rescale_continuous (ε : {a : ℝ // 0 < a}) : Continuous (φ.rescale ε) :=
  continuous_const.mul (φ.smooth.continuous.comp (continuous_id.div_const _))

/-- Positive rescaling preserves compact support of a mollifier; [BI-3.1]. -/
theorem rescale_compactSupport (ε : {a : ℝ // 0 < a}) :
    HasCompactSupport (φ.rescale ε) := by
  have hd : HasCompactSupport (fun v : ℝ => φ.toFun (v / (ε : ℝ))) := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using
      (compactSupport φ).comp_smul (inv_ne_zero ε.property.ne')
  exact hd.mul_left

variable (ε : {a : ℝ // 0 < a})

/-- The translated mollifier and mollified interval belong to spatial `L²`;
[BI-3.1], [BI-4.4]. -/
theorem tests_memLp_provider (y : ℝ) :
    MemLp (fun v => φ.rescale ε (y - v)) 2 volume ∧
    MemLp (φ.intervalFunction ε y) 2 volume := by
  have hc := rescale_compactSupport φ ε
  have hf := rescale_continuous φ ε
  have hj : Integrable (orientedInterval y) := by
    have h (a b : ℝ) : MemLp ((Ioc a b).indicator (fun _ => (1 : ℝ))) 1 volume :=
      memLp_indicator_const 1 measurableSet_Ioc.nullMeasurableSet 1 (Or.inr measure_Ioc_lt_top.ne)
    exact memLp_one_iff_integrable.mp ((h 0 y).sub (h y 0))
  have hjc : HasCompactSupport (orientedInterval y) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (oriented_indicator_support y)
  -- Translated densities and convolution tests are continuous with compact support.
  exact ⟨(hf.comp (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
      (hc.comp_homeomorph (Homeomorph.subLeft y)),
    (hc.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hf
      hj.locallyIntegrable).memLp_of_hasCompactSupport
      (hc.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hjc)⟩

end RealMollifier
end GaussianAnalysis
