/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Input
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Scales
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.WorldGood
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Initial.Warm
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Diag
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FreeUl
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Realization service -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet

/-- A good world, with initial terms satisfying the dispersion hypotheses,
provides the two diagram laws in an ultrapower. -/
class GridProduction : Prop where
  produce {T : Tower} [T.Laws]
      {C : Sheet} [C.Length] [C.Complete] [C.Ab] [C.Tensor] [C.Rectangle]
      [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
      (scales : Scales C) {W : World T C} [W.Good] {p : Pairs}
      (hp : p.Valid W.k W.pool)
      (warm : W.Warm (p.work W.pool))
      (U : Ultrafilter ℕ) [FreeUl U] :
    GridInput W.k p (W.toPadGrid.map (UP.diag U C))

end OAI.NumberTheory.BSD.RADCOM.C05
