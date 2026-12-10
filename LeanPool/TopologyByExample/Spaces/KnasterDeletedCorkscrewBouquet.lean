/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffCorkscrew
public import LeanPool.TopologyByExample.Theorems.KnasterDowkerBouquet

/-!
# The Knaster–Kuratowski bouquet over the deleted Tychonoff corkscrew

Applying `KnasterDowkerBouquet` to the deleted Tychonoff corkscrew yields a ZFC example of a
Hausdorff, regular, functionally Hausdorff, countably metacompact space with a dispersion point
that is neither completely regular, strongly connected, nor locally connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The Knaster–Kuratowski bouquet over the deleted Tychonoff corkscrew. -/
abbrev KnasterDeletedCorkscrewBouquet : Type :=
  KnasterDowkerBouquet DeletedTychonoffCorkscrew.Space

namespace KnasterDeletedCorkscrewBouquet

/-- `KnasterDeletedCorkscrewBouquet` is nonempty. -/
theorem nonempty : Nonempty KnasterDeletedCorkscrewBouquet := inferInstance

/-- `KnasterDeletedCorkscrewBouquet` is nontrivial. -/
theorem nontrivial : Nontrivial KnasterDeletedCorkscrewBouquet := inferInstance

/-- `KnasterDeletedCorkscrewBouquet` is Hausdorff. -/
theorem t2Space : T2Space KnasterDeletedCorkscrewBouquet := inferInstance

/-- `KnasterDeletedCorkscrewBouquet` is regular. -/
theorem regularSpace : RegularSpace KnasterDeletedCorkscrewBouquet := inferInstance

/-- `KnasterDeletedCorkscrewBouquet` is functionally Hausdorff. -/
theorem functionallyHausdorffSpace :
    FunctionallyHausdorffSpace KnasterDeletedCorkscrewBouquet := by
  have : TotallySeparatedSpace DeletedTychonoffCorkscrew.Space :=
    DeletedTychonoffCorkscrew.totallySeparatedSpace
  exact inferInstance

/-- `KnasterDeletedCorkscrewBouquet` is not completely regular. -/
theorem not_completelyRegularSpace : ¬CompletelyRegularSpace KnasterDeletedCorkscrewBouquet :=
  KnasterDowkerBouquet.not_completelyRegularSpace_of_not
    DeletedTychonoffCorkscrew.not_completelyRegularSpace

/-- `KnasterDeletedCorkscrewBouquet` is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace KnasterDeletedCorkscrewBouquet := by
  have : CountablyMetacompactSpace DeletedTychonoffCorkscrew.Space :=
    DeletedTychonoffCorkscrew.countablyMetacompactSpace
  exact inferInstance

/-- `KnasterDeletedCorkscrewBouquet` has a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint KnasterDeletedCorkscrewBouquet := by
  have : TotallySeparatedSpace DeletedTychonoffCorkscrew.Space :=
    DeletedTychonoffCorkscrew.totallySeparatedSpace
  exact inferInstance

/-- `KnasterDeletedCorkscrewBouquet` is not strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace KnasterDeletedCorkscrewBouquet :=
  KnasterDowkerBouquet.not_stronglyConnectedSpace

/-- `KnasterDeletedCorkscrewBouquet` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace KnasterDeletedCorkscrewBouquet :=
  KnasterDowkerBouquet.not_locallyConnectedSpace

end KnasterDeletedCorkscrewBouquet

end TopologyByExample
