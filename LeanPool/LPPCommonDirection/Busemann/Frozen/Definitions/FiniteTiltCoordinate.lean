/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import Mathlib.Basic.Real.Basic

/-!
# Finite tilt coordinate

The corresponding coordinate of a real tilt.
-/

@[expose] public section


namespace LPP.Busemann

/-- The corresponding coordinate of a real tilt. -/
def finiteTiltCoordinate (h : ℝ × ℝ) (i : Fin 2) : ℝ :=
  if i.val = 0 then h.1 else h.2

end LPP.Busemann
