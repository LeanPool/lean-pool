/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Defs
import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Prices
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Proof

/-!
# Unconditional arithmetic prices
-/

namespace OAI.NumberTheory.HeckeWeil.T

/-- Arithmetic prices in every dimension at least two. -/
public theorem arithmetic : ArithmeticPrices :=
  letI := Flats.api
  TargetAPI.arithmeticPrices

/-- Prices with extended coefficients. -/
public theorem extended : BigArithmeticPrices :=
  letI := Flats.api
  TargetAPI.bigArithmeticPrices

end OAI.NumberTheory.HeckeWeil.T

namespace OAI.NumberTheory.HeckeWeil

/-- Arithmetic tensor prices. -/
public theorem arithmeticPrices : T.ArithmeticPrices := T.arithmetic

/-- Extended version. -/
public theorem bigArithmeticPrices : T.BigArithmeticPrices := T.extended

end OAI.NumberTheory.HeckeWeil
