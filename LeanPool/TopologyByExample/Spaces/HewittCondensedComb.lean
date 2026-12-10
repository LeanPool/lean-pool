/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.CombSpace
public import LeanPool.TopologyByExample.Theorems.HewittBaseCondensation

/-!
# The Hewitt base condensation over the comb space

Applying `TopologyByExample.HewittBaseCondensation` to `TopologyByExample.CombSpace` produces a
ZFC example of a nontrivial regular Hausdorff, strongly connected, path-connected (hence
arc-connected), countably metacompact space that is not locally connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The Hewitt base condensation over the comb space. -/
abbrev HewittCondensedComb : Type := HewittBaseCondensation CombSpace

namespace HewittCondensedComb

/-- `HewittCondensedComb` is nonempty. -/
theorem nonempty : Nonempty HewittCondensedComb := inferInstance

/-- `HewittCondensedComb` is nontrivial. -/
theorem nontrivial : Nontrivial HewittCondensedComb := inferInstance

/-- `HewittCondensedComb` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton HewittCondensedComb :=
  HewittBaseCondensation.not_subsingleton

/-- `HewittCondensedComb` is regular. -/
theorem regularSpace : RegularSpace HewittCondensedComb :=
  HewittBaseCondensation.regularSpace

/-- `HewittCondensedComb` is Hausdorff. -/
theorem t2Space : T2Space HewittCondensedComb :=
  HewittBaseCondensation.t2Space

/-- `HewittCondensedComb` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace HewittCondensedComb :=
  inferInstance

/-- `HewittCondensedComb` is path preconnected. -/
theorem pathPreconnectedSpace : PathPreconnectedSpace HewittCondensedComb :=
  inferInstance

/-- `HewittCondensedComb` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace HewittCondensedComb :=
  HewittBaseCondensation.arcConnectedSpace

/-- `HewittCondensedComb` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace HewittCondensedComb :=
  HewittBaseCondensation.not_locallyConnectedSpace_of_not CombSpace.not_locallyConnectedSpace

/-- `HewittCondensedComb` is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace HewittCondensedComb :=
  HewittBaseCondensation.countablyMetacompactSpace

end HewittCondensedComb

end TopologyByExample
