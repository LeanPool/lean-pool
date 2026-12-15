/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Theorems.HewittBaseCondensation

/-!
# The Hewitt base condensation over the complete arc space of Rudin's Dowker space

Applying `TopologyByExample.HewittBaseCondensation` to `TopologyByExample.RudinArcSpace` produces
a ZFC example of a nontrivial regular Hausdorff, strongly connected, locally path-connected (hence
arc-connected and locally arc-connected) space that is not countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The Hewitt base condensation over the complete arc space of Rudin's Dowker space. -/
abbrev HewittCondensedRudinArc : Type := HewittBaseCondensation RudinArcSpace

namespace HewittCondensedRudinArc

/-- `HewittCondensedRudinArc` is nonempty. -/
theorem nonempty : Nonempty HewittCondensedRudinArc := inferInstance

/-- `HewittCondensedRudinArc` is nontrivial. -/
theorem nontrivial : Nontrivial HewittCondensedRudinArc := inferInstance

/-- `HewittCondensedRudinArc` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton HewittCondensedRudinArc :=
  HewittBaseCondensation.not_subsingleton

/-- `HewittCondensedRudinArc` is regular. -/
theorem regularSpace : RegularSpace HewittCondensedRudinArc :=
  HewittBaseCondensation.regularSpace

/-- `HewittCondensedRudinArc` is Hausdorff. -/
theorem t2Space : T2Space HewittCondensedRudinArc :=
  HewittBaseCondensation.t2Space

/-- `HewittCondensedRudinArc` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace HewittCondensedRudinArc :=
  inferInstance

/-- `HewittCondensedRudinArc` is path preconnected. -/
theorem pathPreconnectedSpace : PathPreconnectedSpace HewittCondensedRudinArc :=
  inferInstance

/-- `HewittCondensedRudinArc` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace HewittCondensedRudinArc :=
  HewittBaseCondensation.arcConnectedSpace

/-- `HewittCondensedRudinArc` is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace HewittCondensedRudinArc :=
  HewittBaseCondensation.locallyPathConnectedSpace

/-- `HewittCondensedRudinArc` is locally arc connected. -/
theorem locallyArcConnectedSpace : LocallyArcConnectedSpace HewittCondensedRudinArc :=
  HewittBaseCondensation.locallyArcConnectedSpace

/-- `HewittCondensedRudinArc` is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace HewittCondensedRudinArc :=
  HewittBaseCondensation.not_countablyMetacompactSpace_of_not
    RudinArcSpace.not_countablyMetacompactSpace

end HewittCondensedRudinArc

end TopologyByExample
