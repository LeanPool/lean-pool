/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.TychonoffPlank
public import LeanPool.TopologyByExample.Theorems.KnasterDowkerBouquet

/-!
# The Knaster–Kuratowski bouquet over the Tychonoff plank

Applying `KnasterDowkerBouquet` to the Tychonoff plank `[0, ω₁] × [0, ω]` yields a ZFC example of
a Hausdorff, normal, countably metacompact space with a dispersion point that is neither
completely normal, strongly connected, nor locally connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The Knaster–Kuratowski bouquet over the Tychonoff plank `[0, ω₁] × [0, ω]`, modelled with
second factor `OnePoint ℕ` so that the carrier lives in `Type 0`. -/
abbrev KnasterTychonoffPlankBouquet : Type :=
  KnasterDowkerBouquet (OnePoint OmegaOne × OnePoint ℕ)

namespace KnasterTychonoffPlankBouquet

/-- `KnasterTychonoffPlankBouquet` is nonempty. -/
theorem nonempty : Nonempty KnasterTychonoffPlankBouquet := inferInstance

/-- `KnasterTychonoffPlankBouquet` is nontrivial. -/
theorem nontrivial : Nontrivial KnasterTychonoffPlankBouquet := inferInstance

/-- `KnasterTychonoffPlankBouquet` is Hausdorff. -/
theorem t2Space : T2Space KnasterTychonoffPlankBouquet := inferInstance

/-- `KnasterTychonoffPlankBouquet` is normal. -/
theorem normalSpace : NormalSpace KnasterTychonoffPlankBouquet := inferInstance

/-- `KnasterTychonoffPlankBouquet` is not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace KnasterTychonoffPlankBouquet :=
  KnasterDowkerBouquet.not_completelyNormalSpace_of_not
    TychonoffPlank.not_completelyNormalSpace_onePoint

/-- `KnasterTychonoffPlankBouquet` is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace KnasterTychonoffPlankBouquet :=
  inferInstance

/-- `KnasterTychonoffPlankBouquet` has a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint KnasterTychonoffPlankBouquet := by
  have : TotallySeparatedSpace (OnePoint OmegaOne) :=
    (Homeomorph.totallySeparatedSpace_iff (onePointHomeomorphWithTop OmegaOne)).2
      totallySeparatedSpace_of_wellFoundedLT
  have : TotallySeparatedSpace (OnePoint ℕ) :=
    (Homeomorph.totallySeparatedSpace_iff (onePointHomeomorphWithTop ℕ)).2
      totallySeparatedSpace_of_wellFoundedLT
  exact inferInstance

/-- `KnasterTychonoffPlankBouquet` is not strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace KnasterTychonoffPlankBouquet :=
  KnasterDowkerBouquet.not_stronglyConnectedSpace

/-- `KnasterTychonoffPlankBouquet` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace KnasterTychonoffPlankBouquet :=
  KnasterDowkerBouquet.not_locallyConnectedSpace

end KnasterTychonoffPlankBouquet

end TopologyByExample
