/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Input
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Output
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Tail
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Diag
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FreeUl
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Grid extraction service
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet

/-- Positive scores and bounded deficits in good grids at arbitrarily many pairs.
The output may use one further ultrapower; this extension is common across pair counts. -/
class GridExtraction : Prop where
  extract {k : Kinds} {p : Pairs} {pool} (hp : p.Valid k pool) {T : Tower} [T.Laws]
      {C : Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Tensor] [C.Rectangle]
      [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
      {Y : PadGrid T C} (hy : Y.Tail k true p.pad) (h : GridInput k p Y) :
    ∃ U : Ultrafilter ℕ, FreeUl U ∧ GridOutput k p (Y.map (UP.diag U C))

end OAI.NumberTheory.BSD.RADCOM.C05
