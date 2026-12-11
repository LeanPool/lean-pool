/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Lattice

/-!
# Finite edge step

The horizontal or vertical unit step named by a two-element edge index.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- The horizontal or vertical unit step named by a two-element edge index. -/
def finiteEdgeStep (i : Fin 2) : Lattice :=
  if i.val = 0 then (1, 0) else (0, 1)

end LPP.Busemann
