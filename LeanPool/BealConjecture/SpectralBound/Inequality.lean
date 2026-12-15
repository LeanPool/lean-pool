/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Spectral
import LeanPool.BealConjecture.SpectralBound.WarmComparisons
import LeanPool.BealConjecture.SpectralBound.GlobalEstimate
import LeanPool.BealConjecture.Cone
import LeanPool.BealConjecture.Bose.Existence
import LeanPool.BealConjecture.Gauss.Existence
import LeanPool.BealConjecture.Profile.Existence
import LeanPool.BealConjecture.Degree.Penalty
import LeanPool.BealConjecture.Sensor.Main
import LeanPool.BealConjecture.WindowPrice.Existence
import LeanPool.BealConjecture.NeutralSubstitution
import LeanPool.BealConjecture.PrimeEstimate.Main
import LeanPool.BealConjecture.JetBounds.LocalJets
import LeanPool.BealConjecture.Calibration.Calibrate

/-! # Inequality in the Spectral Bound development -/

namespace OAI.NumberTheory.Beal.Spectral

public theorem inequality : SpectralInequality := by
  intro K _ _ _ _ s
  obtain ⟨P⟩ := WindowPrice.from_inputs Gauss.existence WindowPrice.sensorFormula K
  have := Jets.jets K
  have h := SpectralBound.source P s (NeutralSubstitution.rule PrimeEstimate.result P s)
  exact SpectralBound.bound PrimeEstimate.result h (Calibration.calibrate s P)

end OAI.NumberTheory.Beal.Spectral
