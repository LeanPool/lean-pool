/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.SqueezeScale

/-!
# Squeezed state embedding

The explicit embedding used to induce the state and time topology.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- The explicit embedding used to induce the state and time topology. -/
noncomputable def squeezedStateEmbedding (J : Type*) :
    SqueezedState J → ℝ × (J → ℝ)
  | .finite state t =>
      (compressReal t, fun i => squeezeScale t * compressReal (state i))
  | .bottom => (-1, fun _ => 0)
  | .top => (1, fun _ => 0)

end LPP.Busemann
