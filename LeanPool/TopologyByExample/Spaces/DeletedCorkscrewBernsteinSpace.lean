/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffCorkscrew
public import LeanPool.TopologyByExample.Theorems.CompleteBernsteinSpace

/-!
# The complete Bernstein space over the deleted Tychonoff corkscrew

Applying `CompleteBernsteinSpace` to `DeletedTychonoffCorkscrew.Space` yields a ZFC example of a
regular, functionally Hausdorff, countably metacompact, connected, locally connected, totally path
disconnected space that is not completely regular.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The complete Bernstein space over the deleted Tychonoff corkscrew. -/
abbrev DeletedCorkscrewBernsteinSpace : Type :=
  CompleteBernsteinSpace DeletedTychonoffCorkscrew.Space

namespace DeletedCorkscrewBernsteinSpace

/-- `DeletedCorkscrewBernsteinSpace` is nonempty. -/
theorem nonempty : Nonempty DeletedCorkscrewBernsteinSpace := inferInstance

/-- `DeletedCorkscrewBernsteinSpace` is nontrivial. -/
theorem nontrivial : Nontrivial DeletedCorkscrewBernsteinSpace := inferInstance

/-- `DeletedCorkscrewBernsteinSpace` is regular. -/
theorem regularSpace : RegularSpace DeletedCorkscrewBernsteinSpace := by
  let _ : TotallySeparatedSpace DeletedTychonoffCorkscrew.Space :=
    DeletedTychonoffCorkscrew.totallySeparatedSpace
  exact inferInstance

/-- `DeletedCorkscrewBernsteinSpace` is functionally Hausdorff. -/
theorem functionallyHausdorffSpace :
    FunctionallyHausdorffSpace DeletedCorkscrewBernsteinSpace := by
  let _ : TotallySeparatedSpace DeletedTychonoffCorkscrew.Space :=
    DeletedTychonoffCorkscrew.totallySeparatedSpace
  exact inferInstance

/-- `DeletedCorkscrewBernsteinSpace` is not completely regular. -/
theorem not_completelyRegularSpace :
    ¬CompletelyRegularSpace DeletedCorkscrewBernsteinSpace :=
  CompleteBernsteinSpace.not_completelyRegularSpace_of_not
    DeletedTychonoffCorkscrew.not_completelyRegularSpace

/-- `DeletedCorkscrewBernsteinSpace` is countably metacompact. -/
theorem countablyMetacompactSpace :
    CountablyMetacompactSpace DeletedCorkscrewBernsteinSpace := by
  let _ : CountablyMetacompactSpace DeletedTychonoffCorkscrew.Space :=
    DeletedTychonoffCorkscrew.countablyMetacompactSpace
  exact inferInstance

/-- `DeletedCorkscrewBernsteinSpace` is connected. -/
theorem connectedSpace : ConnectedSpace DeletedCorkscrewBernsteinSpace := inferInstance

/-- `DeletedCorkscrewBernsteinSpace` is preconnected. -/
theorem preconnectedSpace : PreconnectedSpace DeletedCorkscrewBernsteinSpace := inferInstance

/-- `DeletedCorkscrewBernsteinSpace` is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace DeletedCorkscrewBernsteinSpace :=
  inferInstance

/-- `DeletedCorkscrewBernsteinSpace` is totally path disconnected. -/
theorem totallyPathDisconnectedSpace :
    TotallyPathDisconnectedSpace DeletedCorkscrewBernsteinSpace := by
  let _ : TotallySeparatedSpace DeletedTychonoffCorkscrew.Space :=
    DeletedTychonoffCorkscrew.totallySeparatedSpace
  exact inferInstance

/-- `DeletedCorkscrewBernsteinSpace` is not strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace DeletedCorkscrewBernsteinSpace := by
  let _ : TotallySeparatedSpace DeletedTychonoffCorkscrew.Space :=
    DeletedTychonoffCorkscrew.totallySeparatedSpace
  exact CompleteBernsteinSpace.not_stronglyConnectedSpace

/-- `DeletedCorkscrewBernsteinSpace` is not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace DeletedCorkscrewBernsteinSpace :=
  CompleteBernsteinSpace.not_biconnectedSpace

end DeletedCorkscrewBernsteinSpace

end TopologyByExample
