/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CorkscrewDispersionTree

/-!
# The Tychonoff corkscrew dispersion tree over a point

Applying `TopologyByExample.CorkscrewDispersionTree` to the one-point space `PUnit` produces a ZFC
counterexample to Conjecture 4: a nontrivial, regular, T₁ (hence Hausdorff and Urysohn), strongly
connected, countably metacompact space with a dispersion point.

This file exports the complete 28-property profile for the space.

This file was written by Gemini (Google's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open TopologicalSpace

namespace TopologyByExample

/-- The Tychonoff corkscrew dispersion tree over the one-point space `PUnit`. -/
abbrev CorkscrewDispersionTreeUnit : Type := CorkscrewDispersionTree PUnit

namespace CorkscrewDispersionTreeUnit

/-- `CorkscrewDispersionTreeUnit` is nonempty. -/
theorem nonempty : Nonempty CorkscrewDispersionTreeUnit := inferInstance

/-- `CorkscrewDispersionTreeUnit` is nontrivial. -/
theorem nontrivial : Nontrivial CorkscrewDispersionTreeUnit := inferInstance

/-- `CorkscrewDispersionTreeUnit` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.not_subsingleton

/-- `CorkscrewDispersionTreeUnit` is T₀. -/
theorem t0Space : T0Space CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.t0Space

/-- `CorkscrewDispersionTreeUnit` is T₁. -/
theorem t1Space : T1Space CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.t1Space

/-- `CorkscrewDispersionTreeUnit` is Hausdorff. -/
theorem t2Space : T2Space CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.t2Space

/-- `CorkscrewDispersionTreeUnit` is Urysohn. -/
theorem t25Space : T25Space CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.t25Space

/-- `CorkscrewDispersionTreeUnit` is not functionally Hausdorff. -/
theorem not_functionallyHausdorffSpace :
    ¬FunctionallyHausdorffSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.not_functionallyHausdorffSpace

/-- `CorkscrewDispersionTreeUnit` is regular. -/
theorem regularSpace : RegularSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.regularSpace

/-- `CorkscrewDispersionTreeUnit` is not completely regular. -/
theorem not_completelyRegularSpace : ¬CompletelyRegularSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.not_completelyRegularSpace

/-- `CorkscrewDispersionTreeUnit` is not normal. -/
theorem not_normalSpace : ¬NormalSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.not_normalSpace

/-- `CorkscrewDispersionTreeUnit` is not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.not_completelyNormalSpace

/-- `CorkscrewDispersionTreeUnit` is not perfectly normal. -/
theorem not_perfectlyNormalSpace : ¬PerfectlyNormalSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.not_perfectlyNormalSpace

/-- `CorkscrewDispersionTreeUnit` is connected. -/
theorem preconnectedSpace : PreconnectedSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.preconnectedSpace

/-- `CorkscrewDispersionTreeUnit` is not path connected. -/
theorem not_pathPreconnectedSpace : ¬PathPreconnectedSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.not_pathPreconnectedSpace

/-- `CorkscrewDispersionTreeUnit` is not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.not_arcConnectedSpace

/-- `CorkscrewDispersionTreeUnit` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.not_locallyConnectedSpace

/-- `CorkscrewDispersionTreeUnit` is not locally path connected. -/
theorem not_locallyPathConnectedSpace : ¬LocallyPathConnectedSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.not_locallyPathConnectedSpace

/-- `CorkscrewDispersionTreeUnit` is not locally arc connected. -/
theorem not_locallyArcConnectedSpace : ¬LocallyArcConnectedSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.not_locallyArcConnectedSpace

/-- `CorkscrewDispersionTreeUnit` is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.biconnectedSpace

/-- `CorkscrewDispersionTreeUnit` has a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.hasDispersionPoint

/-- `CorkscrewDispersionTreeUnit` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.stronglyConnectedSpace

/-- `CorkscrewDispersionTreeUnit` is totally path disconnected. -/
theorem totallyPathDisconnectedSpace :
    TotallyPathDisconnectedSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.totallyPathDisconnectedSpace

/-- `CorkscrewDispersionTreeUnit` is not totally disconnected. -/
theorem not_totallyDisconnectedSpace : ¬TotallyDisconnectedSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.not_totallyDisconnectedSpace

/-- `CorkscrewDispersionTreeUnit` is not totally separated. -/
theorem not_totallySeparatedSpace : ¬TotallySeparatedSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.not_totallySeparatedSpace

/-- `CorkscrewDispersionTreeUnit` is not zero-dimensional. -/
theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.not_zeroDimensionalSpace

/-- `CorkscrewDispersionTreeUnit` is not scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.not_scatteredSpace

/-- `CorkscrewDispersionTreeUnit` is not discrete. -/
theorem not_discreteTopology : ¬DiscreteTopology CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.not_discreteTopology

/-- `CorkscrewDispersionTreeUnit` is not metrizable. -/
theorem not_metrizableSpace : ¬MetrizableSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.not_metrizableSpace

/-- `CorkscrewDispersionTreeUnit` is not completely metrizable. -/
theorem not_isCompletelyMetrizableSpace :
    ¬IsCompletelyMetrizableSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.not_isCompletelyMetrizableSpace

/-- `CorkscrewDispersionTreeUnit` is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace CorkscrewDispersionTreeUnit :=
  CorkscrewDispersionTree.countablyMetacompactSpace

end CorkscrewDispersionTreeUnit

end TopologyByExample
