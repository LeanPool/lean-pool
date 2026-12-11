/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.OutsideLowerOrthants

/-!
# Outside index

Indices for weights outside `V` and unit edges rooted outside its lower orthants.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- Indices for weights outside `V` and unit edges rooted outside its lower orthants. -/
def OutsideIndex (V : Finset Lattice) : Type :=
  Sum {x : Lattice // x ∉ V} ({y : Lattice // y ∈ outsideLowerOrthants V} × Fin 2)

end LPP.Busemann
