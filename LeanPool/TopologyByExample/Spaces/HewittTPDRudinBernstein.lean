/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Theorems.HewittTPDCondensation

/-!
# Hewitt TPD condensation over Rudin's Bernstein space

Applying `HewittTPDCondensation` to `RudinBernsteinSpace` produces a ZFC example
`TopologyByExample.HewittTPDRudinBernstein.Space` that is regular, Hausdorff, strongly connected,
locally connected, totally path disconnected, and not countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample.HewittTPDRudinBernstein

/-- The Hewitt TPD condensation over `RudinBernsteinSpace`. -/
abbrev Space : Type := HewittTPDCondensation RudinBernsteinSpace

/-- `Space` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton Space :=
  HewittTPDCondensation.not_subsingleton

/-- `Space` is Hausdorff. -/
theorem t2Space : T2Space Space :=
  HewittTPDCondensation.t2Space

/-- `Space` is regular. -/
theorem regularSpace : RegularSpace Space :=
  HewittTPDCondensation.regularSpace

/-- `Space` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace Space :=
  inferInstance

/-- `Space` is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace Space :=
  HewittTPDCondensation.locallyConnectedSpace

/-- `Space` is totally path disconnected. -/
theorem totallyPathDisconnectedSpace : TotallyPathDisconnectedSpace Space :=
  HewittTPDCondensation.totallyPathDisconnectedSpace

/-- `Space` is not countably metacompact, because `RudinBernsteinSpace` embeds as a closed
subspace. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace Space :=
  HewittTPDCondensation.not_countablyMetacompactSpace_of_not
    RudinBernsteinSpace.not_countablyMetacompactSpace

end TopologyByExample.HewittTPDRudinBernstein
