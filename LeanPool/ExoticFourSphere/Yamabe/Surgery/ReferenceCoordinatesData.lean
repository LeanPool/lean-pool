/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ExceptionalChart
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Drilling.CapChart

/-! # Converting rectangular corner coordinates -/

namespace ExoticFourSphere

@[expose] public noncomputable section
namespace Yamabe.Surgery

open Manifolds Drilling

/-- Raw cap coordinates to rectangular corner coordinates. -/
def rectangularCoordinates (z : AmbientCapPoint) : CornerCoord :=
  ((z.1.re, z.2.1), (z.1.im, z.2.2))

/-- Raw defined by `e ∘ rectangularCoordinates`. -/
def ExceptionalChart.raw {X : Type} [TopologicalSpace X] [Space X]
    (e : ExceptionalChart X) : AmbientCapPoint → X :=
  e ∘ rectangularCoordinates

end Yamabe.Surgery

end

end ExoticFourSphere
