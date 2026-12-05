/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Marking.Restriction
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Marking.LabelData

/-!
# Marking: Marker
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Marking

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Clutching.MarkedFillings
open scoped Yamabe.NormedInstances

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Marked defined by `W z ∧ Label.MarkedConfiguration p t (restriction j B v z)`. -/
def marked (p : Slope) (t : TorusAngles) (j : DiskBundle → X) (B : Bundle X SpinGaugeGroup)
    (v : DiskBundle → SpinGaugeGroup)
    (W : Configuration X → Prop) (z : Configuration X) : Prop :=
  W z ∧ Label.MarkedConfiguration p t (restriction j B v z)

end Yamabe.TorusCap.Marking

end

end

end ExoticFourSphere
