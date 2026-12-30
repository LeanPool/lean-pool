/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.PairedSkorokhodPath

/-!
# Paired path order graph

The ordered-pair graph of a path in its compact carrier.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- The ordered-pair graph of a path in its compact carrier. -/
def pairedPathOrderGraph (S : Set ℝ) (J : Type*)
    (f : PairedSkorokhodPath S J) : Set (SqueezedState J × SqueezedState J) :=
  pairedOrderGraph S f.val

end LPP.Busemann
