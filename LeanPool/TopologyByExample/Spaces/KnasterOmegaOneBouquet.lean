/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Theorems.KnasterDowkerBouquet
import LeanPool.TopologyByExample.Theorems.Paracompactness

/-!
# The Knaster–Kuratowski bouquet over the first uncountable ordinal

Applying `KnasterDowkerBouquet` to `ω₁` yields a ZFC example of a Hausdorff, completely normal,
countably metacompact space with a dispersion point that is neither perfectly normal, strongly
connected, nor locally connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The Knaster–Kuratowski bouquet over the first uncountable ordinal `ω₁`. -/
abbrev KnasterOmegaOneBouquet : Type := KnasterDowkerBouquet OmegaOne

namespace KnasterOmegaOneBouquet

/-- `KnasterOmegaOneBouquet` is nonempty. -/
theorem nonempty : Nonempty KnasterOmegaOneBouquet := inferInstance

/-- `KnasterOmegaOneBouquet` is nontrivial. -/
theorem nontrivial : Nontrivial KnasterOmegaOneBouquet := inferInstance

/-- `KnasterOmegaOneBouquet` is Hausdorff. -/
theorem t2Space : T2Space KnasterOmegaOneBouquet := inferInstance

/-- `KnasterOmegaOneBouquet` is completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace KnasterOmegaOneBouquet := inferInstance

/-- `KnasterOmegaOneBouquet` is not perfectly normal. -/
theorem not_perfectlyNormalSpace : ¬PerfectlyNormalSpace KnasterOmegaOneBouquet :=
  KnasterDowkerBouquet.not_perfectlyNormalSpace_of_not OmegaOne.not_perfectlyNormalSpace

/-- `KnasterOmegaOneBouquet` is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace KnasterOmegaOneBouquet :=
  inferInstance

/-- `KnasterOmegaOneBouquet` has a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint KnasterOmegaOneBouquet := by
  have : TotallySeparatedSpace OmegaOne := totallySeparatedSpace_of_wellFoundedLT
  exact inferInstance

/-- `KnasterOmegaOneBouquet` is not strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace KnasterOmegaOneBouquet :=
  KnasterDowkerBouquet.not_stronglyConnectedSpace

/-- `KnasterOmegaOneBouquet` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace KnasterOmegaOneBouquet :=
  KnasterDowkerBouquet.not_locallyConnectedSpace

end KnasterOmegaOneBouquet

end TopologyByExample
