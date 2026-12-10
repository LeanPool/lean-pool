/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Theorems.DeletedTychonoffCountablyMetacompact
public import LeanPool.TopologyByExample.Theorems.KnasterDowkerBouquet
import LeanPool.TopologyByExample.Theorems.Separation

/-!
# The Knaster–Kuratowski bouquet over the deleted Tychonoff plank

Applying `KnasterDowkerBouquet` to the deleted Tychonoff plank yields a ZFC example of a
Hausdorff, completely regular, countably metacompact space with a dispersion point that is neither
normal, strongly connected, nor locally connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The Knaster–Kuratowski bouquet over the deleted Tychonoff plank. -/
abbrev KnasterDeletedPlankBouquet : Type := KnasterDowkerBouquet DeletedTychonoffPlank

namespace KnasterDeletedPlankBouquet

/-- `KnasterDeletedPlankBouquet` is nonempty. -/
theorem nonempty : Nonempty KnasterDeletedPlankBouquet := inferInstance

/-- `KnasterDeletedPlankBouquet` is nontrivial. -/
theorem nontrivial : Nontrivial KnasterDeletedPlankBouquet := inferInstance

/-- `KnasterDeletedPlankBouquet` is Hausdorff. -/
theorem t2Space : T2Space KnasterDeletedPlankBouquet := inferInstance

/-- `KnasterDeletedPlankBouquet` is completely regular. -/
theorem completelyRegularSpace : CompletelyRegularSpace KnasterDeletedPlankBouquet := by
  have : WeaklyLocallyCompactSpace DeletedTychonoffPlank :=
    DeletedTychonoffPlank.weaklyLocallyCompactSpace
  have : RegularSpace DeletedTychonoffPlank := inferInstance
  have : CompletelyRegularSpace DeletedTychonoffPlank :=
    completelyRegularSpace_of_regularSpace_of_weaklyLocallyCompactSpace
  exact inferInstance

/-- `KnasterDeletedPlankBouquet` is not normal. -/
theorem not_normalSpace : ¬NormalSpace KnasterDeletedPlankBouquet :=
  KnasterDowkerBouquet.not_normalSpace_of_not DeletedTychonoffPlank.not_normalSpace

/-- `KnasterDeletedPlankBouquet` is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace KnasterDeletedPlankBouquet := by
  have : CountablyMetacompactSpace DeletedTychonoffPlank :=
    DeletedTychonoffPlank.countablyMetacompactSpace
  exact inferInstance

/-- `KnasterDeletedPlankBouquet` has a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint KnasterDeletedPlankBouquet := by
  have : TotallySeparatedSpace DeletedTychonoffPlank :=
    DeletedTychonoffPlank.totallySeparatedSpace
  exact inferInstance

/-- `KnasterDeletedPlankBouquet` is not strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace KnasterDeletedPlankBouquet :=
  KnasterDowkerBouquet.not_stronglyConnectedSpace

/-- `KnasterDeletedPlankBouquet` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace KnasterDeletedPlankBouquet :=
  KnasterDowkerBouquet.not_locallyConnectedSpace

end KnasterDeletedPlankBouquet

end TopologyByExample
