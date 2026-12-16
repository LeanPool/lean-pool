/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic

/-! Measurability of the site weights in the exchange measure. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The exchange weight is measurable given the measurable absolute and common-cut contributions. -/
theorem measurable_pairWeight_of_inputs
    (h_measurable_siteX : ∀ (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem)
      (bL : ℝ) (o : Site),
      Measurable (fun ω : RSample => siteX μ t L d n pr bL ω o) ∧
        Measurable (fun ω : RSample => siteXabs μ t L d n pr bL ω o))
    (h_measurable_siteY : ∀ (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (o : Site),
      Measurable (fun ω : RSample => siteY μ t L d pr ω o))
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem) (e : Bool) (o : Site) :
    Measurable (pairWeight μ t k h₀ B₀ pr e o) := by
  unfold pairWeight siteLambda
  exact ENNReal.measurable_ofReal.comp
    ((h_measurable_siteX μ t _ _ _ _ _ o).2.add (h_measurable_siteY μ t _ _ _ o))

end FPPCurvature
