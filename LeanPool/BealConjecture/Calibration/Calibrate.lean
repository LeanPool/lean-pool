/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.WindowPrice.System
public import LeanPool.BealConjecture.Bose.Existence
public import LeanPool.BealConjecture.Profile.Existence
public import LeanPool.BealConjecture.Calibration.Calibrated
public import LeanPool.BealConjecture.Cone.Costs
public import LeanPool.BealConjecture.Bose
public import LeanPool.BealConjecture.Profile.Rules
public import LeanPool.BealConjecture.JetBounds.JetLaws
import LeanPool.BealConjecture.Calibration.TreeSelect
import LeanPool.BealConjecture.Calibration.MoveCosts
import LeanPool.BealConjecture.Calibration.PolarProof
import LeanPool.BealConjecture.Calibration.Sweep
import LeanPool.BealConjecture.Calibration.Taper
import LeanPool.BealConjecture.Width.Result
import LeanPool.BealConjecture.Segre
import LeanPool.BealConjecture.Degree.Segre

/-! # Calibrate in the Calibration development -/

namespace OAI.NumberTheory.Beal.Calibration

public theorem calibrate {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [JetAPI K]
    (s : Spectral.Input K) (P : WindowPrice.System K) : Calibrated s P.C := by
  have : Degree.SegreTheory := Degree.segreTheory
  exact Tree.calibrate s P.C
    (Width.of_saturated P (fun Z h => Segre.saturated P Z h))
    (sweepUpper K P) (movesAPI s) (polar s P) (taper P s)

end OAI.NumberTheory.Beal.Calibration
