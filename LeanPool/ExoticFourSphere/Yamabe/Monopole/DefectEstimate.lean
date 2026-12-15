/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.CalibrationConditions
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.DefectDefs
import LeanPool.ExoticFourSphere.Yamabe.Monopole.UniformCurrentBounds

/-!
# Monopole: Defect Estimate
-/

namespace ExoticFourSphere

public section

namespace Yamabe.Monopole.Defect

theorem exists_estimates {k : Calibration.Coefficients} (hk : k.CalibrationConditions)
    {L : ℝ} (hL : k.lowerThreshold ≤ L) (M : ℝ) :
    ∃ C, 1 ≤ C ∧ Estimates k L M C :=
  PointwiseIdentity.exists_estimates hk hL M

end Yamabe.Monopole.Defect

end

end ExoticFourSphere
