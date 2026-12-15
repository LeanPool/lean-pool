/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.PointBlowUp
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Theorems.OpenNatExtension

/-!
# The open-natural extension of the indiscrete loop blow-up of the continuum cube

Applying `OpenNatExtension` to `IndiscreteLoopBlowUp ContinuumCube` yields a ZFC example of a
non-T₀, normal, non-completely-normal, ultraconnected (hence strongly connected), arc-connected,
locally path-connected space that is not locally arc connected and not countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The open-natural extension of the indiscrete loop blow-up of the continuum cube. -/
abbrev OpenNatIndiscreteLoopCube : Type := OpenNatExtension (IndiscreteLoopBlowUp ContinuumCube)

namespace OpenNatIndiscreteLoopCube

private instance hasClosedPoint_cube : HasClosedPoint ContinuumCube :=
  ⟨fun _ ↦ 0, isClosed_singleton⟩

private instance nontrivial_loop : Nontrivial (IndiscreteLoopBlowUp ContinuumCube) :=
  (IndiscreteLoopBlowUp.equivBlowUp (X := ContinuumCube)).symm.injective.nontrivial

/-- `OpenNatIndiscreteLoopCube` is nonempty. -/
theorem nonempty : Nonempty OpenNatIndiscreteLoopCube := inferInstance

/-- `OpenNatIndiscreteLoopCube` is nontrivial. -/
theorem nontrivial : Nontrivial OpenNatIndiscreteLoopCube := inferInstance

/-- `OpenNatIndiscreteLoopCube` is not T₀. -/
theorem not_t0Space : ¬T0Space OpenNatIndiscreteLoopCube :=
  OpenNatExtension.not_t0Space_of_not IndiscreteLoopBlowUp.not_t0Space

/-- `OpenNatIndiscreteLoopCube` is ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OpenNatIndiscreteLoopCube := inferInstance

/-- `OpenNatIndiscreteLoopCube` is not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace OpenNatIndiscreteLoopCube := fun h ↦
  ContinuumCube.not_completelyNormalSpace
    (IndiscreteLoopBlowUp.completelyNormalSpace_iff.1
      (OpenNatExtension.completelyNormalSpace_iff.1 h))

/-- `OpenNatIndiscreteLoopCube` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace OpenNatIndiscreteLoopCube := by
  let _ : ArcConnectedSpace ContinuumCube := ContinuumCube.arcConnectedSpace
  let _ : ArcConnectedSpace (IndiscreteLoopBlowUp ContinuumCube) :=
    IndiscreteLoopBlowUp.arcConnectedSpace_iff.2 inferInstance
  exact inferInstance

/-- `OpenNatIndiscreteLoopCube` is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace OpenNatIndiscreteLoopCube := by
  let _ : LocallyArcConnectedSpace ContinuumCube := ContinuumCube.locallyArcConnectedSpace
  let _ : LocallyPathConnectedSpace ContinuumCube := inferInstance
  let _ : LocallyPathConnectedSpace (IndiscreteLoopBlowUp ContinuumCube) :=
    IndiscreteLoopBlowUp.locallyPathConnectedSpace_iff.2 inferInstance
  exact OpenNatExtension.locallyPathConnectedSpace_iff.2 inferInstance

/-- `OpenNatIndiscreteLoopCube` is not locally arc connected. -/
theorem not_locallyArcConnectedSpace : ¬LocallyArcConnectedSpace OpenNatIndiscreteLoopCube :=
  OpenNatExtension.not_locallyArcConnectedSpace_of_not
    IndiscreteLoopBlowUp.not_locallyArcConnectedSpace

/-- `OpenNatIndiscreteLoopCube` is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace OpenNatIndiscreteLoopCube :=
  OpenNatExtension.not_countablyMetacompactSpace

end OpenNatIndiscreteLoopCube

end TopologyByExample
