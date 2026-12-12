/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Theorems.OpenNatExtension

/-!
# The open-natural extension of the Hewitt star condensation over the doubled-sequence circle

Applying `OpenNatExtension` to `HewittStarDoubledCircle` yields a ZFC example of a T₀, non-T₁,
normal, non-completely-normal, ultraconnected (hence strongly connected), arc-connected, locally
path-connected space that is not locally arc connected and not countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The open-natural extension of `HewittStarDoubledCircle`. -/
abbrev OpenNatHewittStar : Type := OpenNatExtension HewittStarDoubledCircle

namespace OpenNatHewittStar

/-- `OpenNatHewittStar` is nonempty. -/
theorem nonempty : Nonempty OpenNatHewittStar := inferInstance

/-- `OpenNatHewittStar` is nontrivial. -/
theorem nontrivial : Nontrivial OpenNatHewittStar := inferInstance

/-- `OpenNatHewittStar` is T₀. -/
theorem t0Space : T0Space OpenNatHewittStar := by
  let _ : T1Space HewittStarDoubledCircle := HewittStarDoubledCircle.t1Space
  exact inferInstance

/-- `OpenNatHewittStar` is ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OpenNatHewittStar := inferInstance

/-- `OpenNatHewittStar` is not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace OpenNatHewittStar := fun h ↦ by
  let _ : CompletelyNormalSpace HewittStarDoubledCircle :=
    OpenNatExtension.completelyNormalSpace_iff.1 h
  let _ : T1Space HewittStarDoubledCircle := HewittStarDoubledCircle.t1Space
  exact HewittStarDoubledCircle.not_t2Space inferInstance

/-- `OpenNatHewittStar` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace OpenNatHewittStar := by
  let _ : ArcConnectedSpace HewittStarDoubledCircle := HewittStarDoubledCircle.arcConnectedSpace
  exact inferInstance

/-- `OpenNatHewittStar` is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace OpenNatHewittStar := by
  let _ : LocallyPathConnectedSpace HewittStarDoubledCircle :=
    HewittStarDoubledCircle.locallyPathConnectedSpace
  exact OpenNatExtension.locallyPathConnectedSpace_iff.2 inferInstance

/-- `OpenNatHewittStar` is not locally arc connected. -/
theorem not_locallyArcConnectedSpace : ¬LocallyArcConnectedSpace OpenNatHewittStar :=
  OpenNatExtension.not_locallyArcConnectedSpace_of_not
    HewittStarDoubledCircle.not_locallyArcConnectedSpace

/-- `OpenNatHewittStar` is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace OpenNatHewittStar :=
  OpenNatExtension.not_countablyMetacompactSpace

end OpenNatHewittStar

end TopologyByExample
