/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Split
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Laws

/-! # Tail padding of grids -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.PadGrid

variable {T : Tower} {C : Sheet} [C.Linear KB] [C.Length] [C.Tensor]

/-- Properties of the trailing system. In particular this ensures types for
trailing arrows, as needed when working with `Split`. -/
structure Tail (Y : PadGrid T C) (k : Kinds) (rw : Bool) (p : Finset ℕ) : Prop where
  split : Y.Split (0 : Shape k) rw p Y
  isGrid {a} : a ⊆ p → (Y.grid a).IsGrid (k.coord a) rw 1

end OAI.NumberTheory.BSD.RADCOM.C05.PadGrid
