/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportTilt
public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Lattice

/-!
# Future cocycle index

A source future-cone cocycle index with a root in I and a target northeast of it.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- A source future-cone cocycle index with a root in I and a target northeast of it. -/
structure FutureCocycleIndex (g : Quadrant → ℝ) (I : Set Lattice) where
  /-- The initial site of the indexed edge. -/
  root : Lattice
  root_mem : root ∈ I
  /-- The terminal site of the indexed edge. -/
  target : Lattice
  target_ge : root ≤ target
  /-- The supporting tilt of the cocycle. -/
  tilt : SupportTilt g
  /-- Selects the right limit when true and the left limit when false. -/
  right : Bool

end LPP.Busemann
