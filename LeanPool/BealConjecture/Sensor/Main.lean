/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Sensor.Formula
public import LeanPool.BealConjecture.Bose.Existence
public import LeanPool.BealConjecture.Profile.Existence
public import LeanPool.BealConjecture.Cone.Costs
public import LeanPool.BealConjecture.Profile.Rules

import LeanPool.BealConjecture.Sensor.FormulaLimit
import LeanPool.BealConjecture.Sensor.Account
import LeanPool.BealConjecture.Sensor.Send

/-! Main theorem on sensor costs. -/


namespace OAI.NumberTheory.Beal.WindowPrice

public theorem sensorFormula : SensorFormula := by
  intro K _ _ X _ _ A J D _ _ N P
  refine ⟨Mux.formula_limit ?_, P.bounded⟩
  exact fun R => R.bracket_of_cost R.cost_full

end OAI.NumberTheory.Beal.WindowPrice
