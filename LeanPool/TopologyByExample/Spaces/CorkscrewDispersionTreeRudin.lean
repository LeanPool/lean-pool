/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Theorems.NormalCountablyMetacompact
public import LeanPool.TopologyByExample.Theorems.PSpaces
public import LeanPool.TopologyByExample.Theorems.CorkscrewDispersionTree

/-!
# The Tychonoff corkscrew dispersion tree over Rudin's Dowker space

Applying `TopologyByExample.CorkscrewDispersionTree` to Rudin's Dowker space
`TopologyByExample.RudinDowker.Space` produces a ZFC counterexample to Conjecture 4 that is not
countably metacompact: a nontrivial, regular, T₁ (hence Hausdorff and Urysohn), strongly connected
space with a dispersion point that fails countable metacompactness.

This file exports the complete 28-property profile for the space.

This file was written by Gemini (Google's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open TopologicalSpace

namespace TopologyByExample

/-- The Tychonoff corkscrew dispersion tree over Rudin's Dowker space. -/
abbrev CorkscrewDispersionTreeRudin : Type := CorkscrewDispersionTree RudinDowker.Space

namespace CorkscrewDispersionTreeRudin

/-- `CorkscrewDispersionTreeRudin` is nonempty. -/
theorem nonempty : Nonempty CorkscrewDispersionTreeRudin := inferInstance

/-- `CorkscrewDispersionTreeRudin` is nontrivial. -/
theorem nontrivial : Nontrivial CorkscrewDispersionTreeRudin := inferInstance

/-- `CorkscrewDispersionTreeRudin` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.not_subsingleton

/-- `CorkscrewDispersionTreeRudin` is T₀. -/
theorem t0Space : T0Space CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.t0Space

/-- `CorkscrewDispersionTreeRudin` is T₁. -/
theorem t1Space : T1Space CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.t1Space

/-- `CorkscrewDispersionTreeRudin` is Hausdorff. -/
theorem t2Space : T2Space CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.t2Space

/-- `CorkscrewDispersionTreeRudin` is Urysohn. -/
theorem t25Space : T25Space CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.t25Space

/-- `CorkscrewDispersionTreeRudin` is not functionally Hausdorff. -/
theorem not_functionallyHausdorffSpace :
    ¬FunctionallyHausdorffSpace CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.not_functionallyHausdorffSpace

/-- `CorkscrewDispersionTreeRudin` is regular. -/
theorem regularSpace : RegularSpace CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.regularSpace

/-- `CorkscrewDispersionTreeRudin` is not completely regular. -/
theorem not_completelyRegularSpace : ¬CompletelyRegularSpace CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.not_completelyRegularSpace

/-- `CorkscrewDispersionTreeRudin` is not normal. -/
theorem not_normalSpace : ¬NormalSpace CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.not_normalSpace

/-- `CorkscrewDispersionTreeRudin` is not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.not_completelyNormalSpace

/-- `CorkscrewDispersionTreeRudin` is not perfectly normal. -/
theorem not_perfectlyNormalSpace : ¬PerfectlyNormalSpace CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.not_perfectlyNormalSpace

/-- `CorkscrewDispersionTreeRudin` is connected. -/
theorem preconnectedSpace : PreconnectedSpace CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.preconnectedSpace

/-- `CorkscrewDispersionTreeRudin` is not path connected. -/
theorem not_pathPreconnectedSpace : ¬PathPreconnectedSpace CorkscrewDispersionTreeRudin := by
  have : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  exact CorkscrewDispersionTree.not_pathPreconnectedSpace

/-- `CorkscrewDispersionTreeRudin` is not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace CorkscrewDispersionTreeRudin := by
  have : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  exact CorkscrewDispersionTree.not_arcConnectedSpace

/-- `CorkscrewDispersionTreeRudin` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace CorkscrewDispersionTreeRudin := by
  have : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  exact CorkscrewDispersionTree.not_locallyConnectedSpace

/-- `CorkscrewDispersionTreeRudin` is not locally path connected. -/
theorem not_locallyPathConnectedSpace :
    ¬LocallyPathConnectedSpace CorkscrewDispersionTreeRudin := by
  have : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  exact CorkscrewDispersionTree.not_locallyPathConnectedSpace

/-- `CorkscrewDispersionTreeRudin` is not locally arc connected. -/
theorem not_locallyArcConnectedSpace :
    ¬LocallyArcConnectedSpace CorkscrewDispersionTreeRudin := by
  have : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  exact CorkscrewDispersionTree.not_locallyArcConnectedSpace

/-- `CorkscrewDispersionTreeRudin` is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace CorkscrewDispersionTreeRudin := by
  have : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  exact CorkscrewDispersionTree.biconnectedSpace

/-- `CorkscrewDispersionTreeRudin` has a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint CorkscrewDispersionTreeRudin := by
  have : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  exact CorkscrewDispersionTree.hasDispersionPoint

/-- `CorkscrewDispersionTreeRudin` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.stronglyConnectedSpace

/-- `CorkscrewDispersionTreeRudin` is totally path disconnected. -/
theorem totallyPathDisconnectedSpace :
    TotallyPathDisconnectedSpace CorkscrewDispersionTreeRudin := by
  have : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  exact CorkscrewDispersionTree.totallyPathDisconnectedSpace

/-- `CorkscrewDispersionTreeRudin` is not totally disconnected. -/
theorem not_totallyDisconnectedSpace : ¬TotallyDisconnectedSpace CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.not_totallyDisconnectedSpace

/-- `CorkscrewDispersionTreeRudin` is not totally separated. -/
theorem not_totallySeparatedSpace : ¬TotallySeparatedSpace CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.not_totallySeparatedSpace

/-- `CorkscrewDispersionTreeRudin` is not zero-dimensional. -/
theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.not_zeroDimensionalSpace

/-- `CorkscrewDispersionTreeRudin` is not scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.not_scatteredSpace

/-- `CorkscrewDispersionTreeRudin` is not discrete. -/
theorem not_discreteTopology : ¬DiscreteTopology CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.not_discreteTopology

/-- `CorkscrewDispersionTreeRudin` is not metrizable. -/
theorem not_metrizableSpace : ¬MetrizableSpace CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.not_metrizableSpace

/-- `CorkscrewDispersionTreeRudin` is not completely metrizable. -/
theorem not_isCompletelyMetrizableSpace :
    ¬IsCompletelyMetrizableSpace CorkscrewDispersionTreeRudin :=
  CorkscrewDispersionTree.not_isCompletelyMetrizableSpace

/-- `CorkscrewDispersionTreeRudin` is not countably metacompact, since Rudin's Dowker space embeds
as a closed subspace. -/
theorem not_countablyMetacompactSpace :
    ¬CountablyMetacompactSpace CorkscrewDispersionTreeRudin := by
  refine CorkscrewDispersionTree.not_countablyMetacompactSpace_of_not fun h ↦ ?_
  let := h
  exact RudinDowker.not_countablyParacompactSpace
    countablyParacompactSpace_of_normal_countablyMetacompact

end CorkscrewDispersionTreeRudin

end TopologyByExample
