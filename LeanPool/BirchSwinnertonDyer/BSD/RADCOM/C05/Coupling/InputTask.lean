/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Input
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Bridge

/-! # Statement of the coupling input theorem -/

namespace OAI.NumberTheory.BSD.RADCOM.C05

/-- The statement that every tower with laws, levels and bridge satisfies `CouplingInput`. -/
public class CouplingInputTheory : Prop where
  input (T : Tower) [T.Laws] [T.Levels] [T.Bridge] : T.CouplingInput

end OAI.NumberTheory.BSD.RADCOM.C05
