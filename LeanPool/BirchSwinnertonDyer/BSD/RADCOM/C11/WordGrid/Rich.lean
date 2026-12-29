/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.WordGrid.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Extras
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FreeUl
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

namespace OAI.NumberTheory.BSD.RADCOM.C11.GridRich
open Sheet

universe u

public class Service : Prop where
  rich {ι : Type u} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U] (N : Sheet)
      [N.Tensor] [N.Rectangle] [N.Length] [N.ProductLength] [N.Reg]
      [N.Linear KB] [N.Compatible KB]
      (h : ∃ X : N.Ob, 0 < X.rk ∧ X.rk < 1) :
    GridRich (UP U (fun _ => N))

end OAI.NumberTheory.BSD.RADCOM.C11.GridRich
