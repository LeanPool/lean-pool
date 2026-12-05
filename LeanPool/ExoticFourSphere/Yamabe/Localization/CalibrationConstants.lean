/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.CalibrationConditions

/-! Calibration constants selected from pre-precision bound B. -/

namespace ExoticFourSphere

@[expose] public noncomputable section

namespace Yamabe.Localization.HybridGeometry
open Monopole
open Calibration

/-- Amplification applied to the AK weight. -/
def weightFactor (B : ℝ) : ℝ := B * max coefficients.lowerThreshold (8 * B ^ 2)

/-- Max weight defined by `weightFactor B * B`. -/
def maxWeight (B : ℝ) : ℝ := weightFactor B * B

/-- Calibration bound defined by `coefficients.estimateConstant (maxWeight B)`. -/
def calibrationBound (B : ℝ) : ℝ := coefficients.estimateConstant (maxWeight B)

/-- Tolerance for torsion and regular-orbit distance. -/
def torsionTolerance (B : ℝ) : ℝ := (calibrationBound B)⁻¹

end Yamabe.Localization.HybridGeometry

end

end ExoticFourSphere
