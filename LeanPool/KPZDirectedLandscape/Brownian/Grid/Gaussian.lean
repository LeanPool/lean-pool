/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Grid.Cells
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Group.Arithmetic

/-! Independent Gaussian grid cells, their sampled heights, and the diffusion-two kernel. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace KPZDirectedLandscape.Brownian

/-- The probability law of the independent centered cell increments. -/
@[expose] noncomputable def gridGaussian (d : ℝ≥0) (a : ℝ) (J : Finset ℝ) :
    Measure (J → ℝ) :=
  Measure.pi (fun x => gaussianReal 0 (gridIncrementVariance d a J x))

/-- Grid heights with initial height `z` and signed drift `m`. -/
@[expose] noncomputable def gridHeights (a m z : ℝ) (J : Finset ℝ)
    (w : J → ℝ) : J → ℝ :=
  fun x => z + gridBrownian a J w x + m * ((x : ℝ) - a)

theorem measurable_gridHeights (a m z : ℝ) (J : Finset ℝ) :
    Measurable (gridHeights a m z J) := by
  classical
  refine Measurable.of_eval fun x => ?_
  unfold gridHeights gridBrownian
  refine (measurable_const.add (Finset.measurable_sum _ fun y _ => ?_)).add measurable_const
  split_ifs
  · exact measurable_pi_apply y
  · exact measurable_const

/-- The observed heights under the anchored Gaussian grid law. -/
@[expose] noncomputable def gridLaw (d : ℝ≥0) (a m : ℝ) (J : Finset ℝ) :
    Measure (J → ℝ) :=
  (gridGaussian d a J).map (gridHeights a m 0 J)

theorem gaussianReal_two_mul_eq_withDensity (z : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    gaussianReal z (2 * T) =
      volume.withDensity (fun y =>
        ENNReal.ofReal
          (Real.exp (-((z - y) ^ 2) / (4 * (T : ℝ))) / Real.sqrt (4 * Real.pi * (T : ℝ)))) := by
  rw [gaussianReal_of_var_ne_zero z (ne_of_gt (mul_pos (by norm_num) hT)), gaussianPDF_def]
  congr 1
  funext y
  rw [gaussianPDFReal_def]
  push_cast
  congr 1
  rw [div_eq_mul_inv, mul_comm]
  congr 2 <;> ring_nf

end KPZDirectedLandscape.Brownian
