/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.FeeAPI
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.GetsAPI
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.ScoreAPI
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.WidthAPI
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.ReductionAPI
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.ReductionAPI.Consequences

/-! # Interface for tariff results -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

/-- Both headline theorems about prices. -/
class TargetAPI : Prop where
  arithmeticPrices : ArithmeticPrices
  bigArithmeticPrices : BigArithmeticPrices

/-- Interface for use by applications; see `api`. -/
class API : Prop extends TargetAPI, SystemAPI, WidthAPI, ScoreAPI, GetsAPI, VolAPI, StripAPI,
    ReductionAPI, FeeAPI

end OAI.NumberTheory.HeckeWeil.T
