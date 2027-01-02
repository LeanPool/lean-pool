/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Frame.Disintegration
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Frame.Laws
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FullScale

/-! # Existence of frame disintegrations -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.SF

/-- The property that every tower and sheet with the required structure and frame laws admits a
`Disintegration`. -/
class JointTheory : Prop where
  exists_disintegration (T : Tower) [T.Laws] (C : Sheet)
    [C.Ab] [C.Linear KB] [C.Tensor] [C.Rectangle] [C.Compatible KB] [C.Biexact]
    [C.Length] [C.ProductLength] [C.Complete] [C.FullScale] [Frame.Laws T C] :
    Nonempty (Disintegration T C)

end OAI.NumberTheory.BSD.RADCOM.SF
