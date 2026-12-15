/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Calibration.SweepDefinitions
public import LeanPool.BealConjecture.Profile.Existence
public import LeanPool.BealConjecture.WindowPrice.System
public import LeanPool.BealConjecture.Profile.Rules
public import LeanPool.BealConjecture.JetBounds.JetLaws
import LeanPool.BealConjecture.Calibration.SweepTag
import LeanPool.BealConjecture.Calibration.SweepNoise
import LeanPool.BealConjecture.SectorTap.Sweep

/-! # Sweep in the Calibration development -/

public section

namespace OAI.NumberTheory.Beal.Calibration
open Filter

theorem sweepUpper (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [JetAPI K] (S : WindowPrice.System K) :
    ∀ᶠ g in atTop, SweepUpper K g S.C.cost :=
  SweepData.sweepUpper_of_estimates S
    (SweepData.noiseEstimate K (ProbeCalculus.SectorTap.sweep_entropy K))
    (.of_forall (SweepData.tagEstimate K))

end OAI.NumberTheory.Beal.Calibration
