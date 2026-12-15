/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.PairedSkorokhodPathMeasurableSpace

/-!
# Paired skorokhod path borel space

This measurable structure is Borel for the actual topology on paired paths.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- This measurable structure is Borel for the actual topology on paired paths. -/
instance (priority := 2000) pairedSkorokhodPathBorelSpace
    (S : Set ℝ) (J : Type*) : BorelSpace (PairedSkorokhodPath S J) := ⟨rfl⟩

end LPP.Busemann
