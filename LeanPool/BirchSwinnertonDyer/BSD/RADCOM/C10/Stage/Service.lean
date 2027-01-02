/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Stage.Variation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Rec.WingReturn

/-!
# First variation services
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

/-- The hypothesis that every lawful kit satisfies first variation. -/
class FirstVarService : Prop where
  out (s : Kit) [s.Law] : s.FirstVar

/-- The hypothesis that every lawful kit with wing returns admits wing lifts. -/
class WingLiftService : Prop where
  out (s : Kit) [s.Law] [s.WingReturn] : s.WingLift

end OAI.NumberTheory.BSD.RADCOM.C10
