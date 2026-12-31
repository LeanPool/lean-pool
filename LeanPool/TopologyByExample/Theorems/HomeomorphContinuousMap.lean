/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic

/-! # Continuous maps underlying homeomorphisms -/

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The bundled continuous map underlying a homeomorphism. -/
public abbrev Homeomorph.asContinuousMap (e : X ≃ₜ Y) : C(X, Y) := ⟨e, e.continuous⟩

/-- The underlying function of the bundled continuous map is the original homeomorphism. -/
public theorem Homeomorph.coe_asContinuousMap (e : X ≃ₜ Y) : (e.asContinuousMap : X → Y) = e := rfl
