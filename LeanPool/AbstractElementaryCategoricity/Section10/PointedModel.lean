/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.MinimalData

/-! # Pointed model -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder

/-- A model with a distinguished strong copy of `M₀` and the legacy `D.Delta` invariant.
Membership in Proposition 10.6's fixed-diagram scheme additionally requires
`PointedCopies.RealizesDiagram`, defined in `ResultsSupport`. -/
structure PointedModel (K : AbstractElementaryClass.{u}) (D : MinimalData K) where
  /-- The underlying class model of the pointed structure. -/
  M : Model K.τ
  /-- The distinguished embedding of the minimal base into the model. -/
  copy : Language.Embedding K.τ D.M0.carrier M.carrier
  copy_strong : K.Strong copy
  hasDiagram : D.Delta M copy

end
end AEC
