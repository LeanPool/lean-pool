/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.PairedPathOrderGraph

/-!
# Paired graph vietoris generators

The upper and lower Vietoris sets of the actual ordered-pair graphs.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- The upper and lower Vietoris sets of the actual ordered-pair graphs. -/
def pairedGraphVietorisGenerators (S : Set ℝ) (J : Type*) :
    Set (Set (PairedSkorokhodPath S J)) :=
  {V | ∃ U : Set (SqueezedState J × SqueezedState J), IsOpen U ∧
      V = {f | pairedPathOrderGraph S J f ⊆ U}} ∪
    {V | ∃ U : Set (SqueezedState J × SqueezedState J), IsOpen U ∧
      V = {f | (pairedPathOrderGraph S J f ∩ U).Nonempty}}

end LPP.Busemann
