/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Stage.Variation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Rec.WingReturn

/-!
# First variation services
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

class FirstVarService : Prop where
  out (s : Kit) [s.Law] : s.FirstVar

class WingLiftService : Prop where
  out (s : Kit) [s.Law] [s.WingReturn] : s.WingLift

end OAI.NumberTheory.BSD.RADCOM.C10
