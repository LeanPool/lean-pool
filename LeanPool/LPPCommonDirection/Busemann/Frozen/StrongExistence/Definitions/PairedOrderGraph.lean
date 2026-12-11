/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.PairedTraceLE

/-!
# Paired order graph

The compact graph of all ordered pairs from a paired path.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- The compact graph of all ordered pairs from a paired path. -/
def pairedOrderGraph {J : Type*} (S : Set ℝ) (f : RawPairedTrace S J) :
    Set (SqueezedState J × SqueezedState J) :=
  {z | z.1 ∈ pairedTraceGraph S f ∧ z.2 ∈ pairedTraceGraph S f ∧
    pairedTraceLE S f z.1 z.2}

end LPP.Busemann
