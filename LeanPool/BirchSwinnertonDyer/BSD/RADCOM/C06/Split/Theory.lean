/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Split.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralTensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Here
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Defs

/-!
# Splitting service
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

/-- The property that every suitable category `W` satisfies `Splitting W.N`. -/
class SplittingTheory : Prop where
  splitting (W : Coh) [W.Here] [W.Dense] [W.Trimmed] [W.Scaled] [W.Monster] : Splitting W.N

end OAI.NumberTheory.BSD.RADCOM
