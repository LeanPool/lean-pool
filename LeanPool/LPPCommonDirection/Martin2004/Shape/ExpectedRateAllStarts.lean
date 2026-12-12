/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.Translate
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.TranslationEquiv
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.UniformShapeAllStarts
public import LeanPool.LPPCommonDirection.Martin2004.Shape.ExpectedRateUniform
import Mathlib.Tactic

/-!
# Expected-rate shape limits from every start

The uniform origin estimate gives normalized passage convergence from every lattice start.
This is a routine translation and normalization of the shape estimate (2.2) of
arXiv:1510.00860v2, applied to the expected-rate shape.
-/

public section

open MeasureTheory Filter Set LPPDifferentiability
open scoped ENNReal NNReal Topology

namespace LPP

/-- The uniform origin shape estimate gives normalized passage convergence
from every fixed lattice start. This is a routine consequence of the shape estimate
(2.2) of arXiv:1510.00860v2. -/
theorem ae_normalized_passage_shape_all_starts
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hneg : (∫⁻ t in Iio (0 : ℝ), (μ (Iic t)) ^ (1 / 2 : ℝ)) < ∞)
    (hpos : (∫⁻ t in Ioi (0 : ℝ), (μ (Ioi t)) ^ (1 / 2 : ℝ)) < ∞)
    (g : Quadrant → ℝ) (hg : IsExpectedRateShape μ g) :
    ∀ᵐ ω ∂environmentLaw μ, ∀ x : Lattice, ∀ d : ℕ → ℕ × ℕ,
      (∀ n, (d n).1 + (d n).2 = n) →
      Tendsto (fun n => lastPassage ω x (d n) / (n : ℝ) -
        g (Real.toNNReal (((d n).1 : ℝ) / (n : ℝ)),
          Real.toNNReal (1 - ((d n).1 : ℝ) / (n : ℝ)))) atTop (𝓝 0) := by
  classical
  obtain ⟨_, hhom, hshape⟩ := ae_uniform_of_isExpectedRateShape μ hneg hpos hg
  exact ae_normalized_passage_shape_all_starts_of_origin μ g hhom hshape

end LPP

end
