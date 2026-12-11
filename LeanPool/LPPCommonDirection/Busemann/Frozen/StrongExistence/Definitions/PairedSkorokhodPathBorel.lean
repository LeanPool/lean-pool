/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.PairedSkorokhodPathTopologicalSpace

/-!
# Paired skorokhod path borel

Name the Borel measurable space determined by the generated path topology.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- Name the Borel measurable space determined by the generated path topology. -/
@[instance_reducible]
noncomputable def pairedSkorokhodPathBorel (S : Set ℝ) (J : Type*) :
    MeasurableSpace (PairedSkorokhodPath S J) :=
  borel (PairedSkorokhodPath S J)

end LPP.Busemann
