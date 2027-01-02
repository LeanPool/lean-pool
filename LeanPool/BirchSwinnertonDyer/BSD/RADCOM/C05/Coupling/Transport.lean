/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.WorldGood
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.MapDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.ProductDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.Sym

/-!
# Transport of worlds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

/-- The world over `D` obtained by mapping the pad grid of `W` along the sheet map `F`. -/
def World.transport {T : Tower} {C D : Sheet} (W : World T C) (F : C.Map D) :
    World T D :=
  ⟨W.toPadGrid.map F, W.k, W.pool⟩

/-- The statement that transporting a good world along a suitable sheet map again gives a good
world. -/
class WorldTransport : Prop where
  good {T : Tower} [T.Laws]
      {C : Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Tensor]
      [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
      {D : Sheet} [D.Length] [D.Ranked] [D.Ab] [D.Tensor]
      [D.Rectangle] [D.ProductLength] [D.Biexact] [D.Linear KB] [D.Compatible KB]
      (W : World T C) [W.Good]
      (F : C.Map D) [F.Total] [F.PP] [F.LengthPreserving] [F.StrictAdd]
      [F.Sym] [F.StrictMul] [F.Linear KB]
      (hi : Function.Injective F.ob) :
      (W.transport F).Good

end OAI.NumberTheory.BSD.RADCOM.C05
