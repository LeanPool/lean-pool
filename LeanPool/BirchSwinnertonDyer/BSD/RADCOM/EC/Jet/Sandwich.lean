/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Raster.SandwichSpec
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.Rows

/-! # Sandwich theorem statement -/

namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

/-- Every curve satisfies the sandwich specification for its adapted data. -/
public class SandwichThm : Prop where
  spec (E : Curve) : SandwichSpec E.adapt

end OAI.NumberTheory.BSD.RADCOM.C04.Raster
