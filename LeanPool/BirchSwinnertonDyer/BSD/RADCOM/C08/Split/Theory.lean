/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Saturation.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FullScale
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Splitting theory for rank ultralimits
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split

open Sheet

/-- Theorem interface: representations split in ultrapowers of a saturated splitting sheet. -/
class Theory : Prop where
  splitting (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    [C.Ab] [C.Complete] [C.FullScale] [C.Sat] [Splitting C]
    (char : ℚ →+* (1 : C.Ob).End)
    {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U] :
    RepSplitting (UP U (fun _ => C))

end OAI.NumberTheory.BSD.RADCOM.Split
