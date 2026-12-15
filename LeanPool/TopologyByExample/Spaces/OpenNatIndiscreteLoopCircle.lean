/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.PointBlowUp
public import LeanPool.TopologyByExample.Spaces.Circle
public import LeanPool.TopologyByExample.Theorems.OpenNatExtension
public import LeanPool.TopologyByExample.Theorems.PathToArc

/-!
# The open-natural extension of the indiscrete loop blow-up of the circle

Applying `OpenNatExtension` to `IndiscreteLoopBlowUp Circle` yields a ZFC example of a non-T₀,
completely normal, ultraconnected (hence strongly connected), arc-connected, locally path-connected
space that is not locally arc connected and not countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The open-natural extension of the indiscrete loop blow-up of the circle. -/
abbrev OpenNatIndiscreteLoopCircle : Type := OpenNatExtension (IndiscreteLoopBlowUp Circle)

namespace OpenNatIndiscreteLoopCircle

private instance hasClosedPoint_circle : HasClosedPoint Circle :=
  ⟨1, isClosed_singleton⟩

private instance nontrivial_loop : Nontrivial (IndiscreteLoopBlowUp Circle) :=
  (IndiscreteLoopBlowUp.equivBlowUp (X := Circle)).symm.injective.nontrivial

/-- `OpenNatIndiscreteLoopCircle` is nonempty. -/
theorem nonempty : Nonempty OpenNatIndiscreteLoopCircle := inferInstance

/-- `OpenNatIndiscreteLoopCircle` is nontrivial. -/
theorem nontrivial : Nontrivial OpenNatIndiscreteLoopCircle := inferInstance

/-- `OpenNatIndiscreteLoopCircle` is not T₀. -/
theorem not_t0Space : ¬T0Space OpenNatIndiscreteLoopCircle :=
  OpenNatExtension.not_t0Space_of_not IndiscreteLoopBlowUp.not_t0Space

/-- `OpenNatIndiscreteLoopCircle` is ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OpenNatIndiscreteLoopCircle := inferInstance

/-- `OpenNatIndiscreteLoopCircle` is completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace OpenNatIndiscreteLoopCircle := by
  let _ : CompletelyNormalSpace (IndiscreteLoopBlowUp Circle) :=
    IndiscreteLoopBlowUp.completelyNormalSpace_iff.2 inferInstance
  exact inferInstance

/-- `OpenNatIndiscreteLoopCircle` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace OpenNatIndiscreteLoopCircle := by
  let _ : ArcConnectedSpace Circle := arcConnectedSpace_of_t2_pathPreconnected
  let _ : ArcConnectedSpace (IndiscreteLoopBlowUp Circle) :=
    IndiscreteLoopBlowUp.arcConnectedSpace_iff.2 inferInstance
  exact inferInstance

/-- `OpenNatIndiscreteLoopCircle` is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace OpenNatIndiscreteLoopCircle := by
  let _ : LocallyPathConnectedSpace Circle := TopologyByExample.Circle.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace (IndiscreteLoopBlowUp Circle) :=
    IndiscreteLoopBlowUp.locallyPathConnectedSpace_iff.2 inferInstance
  exact OpenNatExtension.locallyPathConnectedSpace_iff.2 inferInstance

/-- `OpenNatIndiscreteLoopCircle` is not locally arc connected. -/
theorem not_locallyArcConnectedSpace : ¬LocallyArcConnectedSpace OpenNatIndiscreteLoopCircle :=
  OpenNatExtension.not_locallyArcConnectedSpace_of_not
    IndiscreteLoopBlowUp.not_locallyArcConnectedSpace

/-- `OpenNatIndiscreteLoopCircle` is not countably metacompact. -/
theorem not_countablyMetacompactSpace :
    ¬CountablyMetacompactSpace OpenNatIndiscreteLoopCircle :=
  OpenNatExtension.not_countablyMetacompactSpace

end OpenNatIndiscreteLoopCircle

end TopologyByExample
