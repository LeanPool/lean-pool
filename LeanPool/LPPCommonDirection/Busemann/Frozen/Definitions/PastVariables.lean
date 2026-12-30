/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessSample

/-!
# Past variables

The weights outside every northeast cone rooted in I.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- The weights outside every northeast cone rooted in I. -/
def pastVariables (I : Set Lattice) (s : ProcessSample) :
    {x : Lattice // ∀ z ∈ I, ¬ z ≤ x} → ℝ :=
  fun x => s.1 x.val

end LPP.Busemann
