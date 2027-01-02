/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Functors
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Linear.Defs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Linear.Tensor

/-! Tensoring by an object as a linear functor. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob

variable {C : Sheet} [C.Tensor] {K : Type*} [Field K] [C.Linear K] [C.Compatible K]

instance tensorLeftLinear (X : C.Ob) : X.tensorLeft.Linear K where
  sca Y _ a := (sca_tensor' X Y a).symm

instance tensorRightLinear (X : C.Ob) : X.tensorRight.Linear K where
  sca Y _ a := (sca_tensor Y X a).symm

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
