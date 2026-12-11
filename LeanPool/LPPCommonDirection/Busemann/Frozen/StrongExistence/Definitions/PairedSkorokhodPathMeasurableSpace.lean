/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.PairedSkorokhodPathBorel

/-!
# Paired skorokhod path measurable space

The measurable structure is the Borel sigma algebra of the generated topology.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- The measurable structure is the Borel sigma algebra of the generated topology. -/
noncomputable instance (priority := 2000) pairedSkorokhodPathMeasurableSpace
    (S : Set ℝ) (J : Type*) : MeasurableSpace (PairedSkorokhodPath S J) :=
  pairedSkorokhodPathBorel S J

end LPP.Busemann
