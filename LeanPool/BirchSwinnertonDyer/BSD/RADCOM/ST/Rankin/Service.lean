/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Shape.Statement
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Defs

/-! # Service interface for Rankin estimates -/

namespace OAI.NumberTheory.BSD.RADCOM.ST

/-- Rankin upper bound on prime second moment. -/
public class RankinService : Prop where
  bound (E : Curve) : RankinBound E.tr

end OAI.NumberTheory.BSD.RADCOM.ST
