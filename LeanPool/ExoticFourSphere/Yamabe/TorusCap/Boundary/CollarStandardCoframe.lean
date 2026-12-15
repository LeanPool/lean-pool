/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.RotationGroup
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Hexagonal.Frame
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.FramedBundle.Collar
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusCharts

/-!
# Boundary: Collar Standard Coframe
-/

namespace ExoticFourSphere


@[expose] public section
noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open Yamabe.Manifolds Yamabe.Monopole

variable {X : Type} [TopologicalSpace X] [Space X]
variable {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Solder part of `StandardEquation`: the collar coframe is the common hex model.
Self-contained to reduce dependencies. -/
def StandardCoframe (t : Tube X Tor3) (S : FramedBundle X Tor3 SO4)
    (θ : X → TangentFiber X →L[ℝ] E4) : Prop :=
  ∀ z ∈ t.domain, θ (t.embedding z) ∘L diffWithin t.embedding t.domain z =
    SO4.mat (S.frame z) ∘L Hexagonal.frame z

end Yamabe.TorusCap.Boundary.Collar

end

end

end ExoticFourSphere
