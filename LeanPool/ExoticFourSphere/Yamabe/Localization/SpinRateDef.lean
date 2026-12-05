/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.NormedInstances.Basic
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.AlmostKahlerValidDef
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Solder.InducedOrientation

/-!
# Tiny spin rate in a periodic annulus coframe
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section

open scoped Yamabe.NormedInstances

namespace Yamabe.Localization.Holonomy
open Manifolds Monopole
open Set

open Filter Topology

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a point-direction, there is an almost Kähler presentation with
tiny positive-spin connection component, whose coframe differs from
the specified one by rotations stationary in that direction.
A geometric condition used at the fully calibrated reference point. -/
def SmallSpinRateAt (a : X → TwistedAlmostKahler E) (τ : Solder X E4) (x : X) (v : E) (ε : ℝ) :
    Prop :=
  ∃ σ α, ∃ r : X → E4 →L[ℝ] E4, TwistedAlmostKahler.Presents τ.orient τ.metric a σ α x ∧
    (∀ᶠ y in 𝓝 x, τ y = r y ∘L σ y) ∧
    Manifolds.diff r x v = 0 ∧
    |α x (fun _ => v)| ≤ ε

end Yamabe.Localization.Holonomy

end

end

end ExoticFourSphere
