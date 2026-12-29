/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Input
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Bridge

namespace OAI.NumberTheory.BSD.RADCOM.C05

public class CouplingInputTheory : Prop where
  input (T : Tower) [T.Laws] [T.Levels] [T.Bridge] : T.CouplingInput

end OAI.NumberTheory.BSD.RADCOM.C05
