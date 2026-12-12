/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.SierpinskiCircle
public import LeanPool.TopologyByExample.Theorems.OpenNatExtension

/-!
# The open-natural extension of the Sierpiński circle

Applying `OpenNatExtension` to `SierpinskiCircle` yields a ZFC example of a T₀, non-T₁,
completely normal, ultraconnected (hence strongly connected), arc-connected, locally path-connected
space that is not locally arc connected and not countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The open-natural extension of the Sierpiński circle. -/
abbrev OpenNatSierpinskiCircle : Type := OpenNatExtension SierpinskiCircle

namespace OpenNatSierpinskiCircle

/-- `OpenNatSierpinskiCircle` is nonempty. -/
theorem nonempty : Nonempty OpenNatSierpinskiCircle := inferInstance

/-- `OpenNatSierpinskiCircle` is nontrivial. -/
theorem nontrivial : Nontrivial OpenNatSierpinskiCircle := inferInstance

/-- `OpenNatSierpinskiCircle` is T₀. -/
theorem t0Space : T0Space OpenNatSierpinskiCircle := inferInstance

/-- `OpenNatSierpinskiCircle` is ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OpenNatSierpinskiCircle := inferInstance

/-- `OpenNatSierpinskiCircle` is completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace OpenNatSierpinskiCircle := inferInstance

/-- `OpenNatSierpinskiCircle` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace OpenNatSierpinskiCircle := inferInstance

/-- `OpenNatSierpinskiCircle` is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace OpenNatSierpinskiCircle :=
  OpenNatExtension.locallyPathConnectedSpace_iff.2 inferInstance

/-- `OpenNatSierpinskiCircle` is not locally arc connected. -/
theorem not_locallyArcConnectedSpace : ¬LocallyArcConnectedSpace OpenNatSierpinskiCircle :=
  OpenNatExtension.not_locallyArcConnectedSpace_of_not
    SierpinskiCircle.not_locallyArcConnectedSpace

/-- `OpenNatSierpinskiCircle` is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace OpenNatSierpinskiCircle :=
  OpenNatExtension.not_countablyMetacompactSpace

end OpenNatSierpinskiCircle

end TopologyByExample
