/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Localization.PhysicalCore
public import LeanPool.ExoticFourSphere.Yamabe.Localization.TorusAnnulus
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Space
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Coframe

/-!
# Old cap core geometry hypothesis

Combines calibrated-anchor corridor with Euclidean core pocket at the scale
of the tangential lattice.
-/

namespace ExoticFourSphere

@[expose] public noncomputable section

namespace Yamabe.Localization.Holonomy

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E4]

/-- The corridor terminates at a concentric torus inside the old cap.
The cap frame is obtained from the corridor's periodic frame via
rotation winding once in the y direction. -/
def TorusAnnulus.Connects (c : TorusAnnulus X) (inc : DiskBundle → X)
    (capFrame : Solder DiskBundle E4) : Prop :=
  ∀ y : Tor3, c.parametrization =ᶠ[𝓝[c.domain] (c.innerRadius, y)] inc ∘ DiskBundle.ann .old ∧
    capFrame.pull (DiskBundle.ann .old) (c.innerRadius, y) = rot01 (y 1) ∘L c.coframe
      (c.innerRadius, y)

/-- Geometric hypotheses specific to core holonomy control.
Applied pointwise along the path, with the core model fixed before R. -/
def CoreHolonomy (coreModel : CoreModel) (R : ℝ) (hot : Prop) (o : Orientation X) (b
  : HybridGeometry X)
    (inc : DiskBundle → X) (capFrame : Solder DiskBundle E4) : Prop :=
  ∃ h : ℝ, RescaledCore coreModel R hot o b inc h ∧
  ∃ c : TorusAnnulus X, c.innerRadius = coreModel.radiusFactor * h / 2 ∧ c.Valid o b R ∧
    c.Connects inc capFrame

end Yamabe.Localization.Holonomy

end

end ExoticFourSphere
