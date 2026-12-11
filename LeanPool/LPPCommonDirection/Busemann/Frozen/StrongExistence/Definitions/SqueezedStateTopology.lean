/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.SqueezedStateEmbedding

/-!
# Squeezed state topology

Equip the extended state and time carrier with the topology induced by its embedding.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- Equip the extended state and time carrier with the topology induced by its embedding. -/
@[instance_reducible]
noncomputable def squeezedStateTopology (J : Type*) : TopologicalSpace (SqueezedState J) :=
  TopologicalSpace.induced (squeezedStateEmbedding J) inferInstance

end LPP.Busemann
