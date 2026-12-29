/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Compare.AbelUpTo
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Abel.Task
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Exact
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Abel.UpToIso
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Abel.Proof

/-! Service bridge for universal property up to isomorphism. -/

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

public instance abelUpToTheory : AbelUpToTheory where
  extend j _ _ _ _ _ _ k _ _ _ _ := AbelTheory.extendUpToIso j k

end OAI.NumberTheory.BSD.RADCOM.Sheet
