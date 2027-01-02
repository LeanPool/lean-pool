/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NarrowTarget
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NarrowLinear

/-! # Linearity of corestriction to a wide subcategory -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

variable {C D : Sheet} [D.Ab] (F : C.Map D)
    {P : D.Ob → Prop} [Wide P] (h : ∀ X, P (F.ob X))
    {K : Type*} [Field K] [C.Linear K] [D.Linear K]

instance [F.Linear K] : (F.narrowTarget h).Linear K where
  sca X a d := Arr.widen_injective (Linear.sca (F := F) X a d)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
