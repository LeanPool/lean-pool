/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.BingPart01
public import LeanPool.TopologyByExample.Spaces.OmegaOnePlusOne
public import LeanPool.TopologyByExample.Theorems.BiconnectedBridgeParacompact
public import LeanPool.TopologyByExample.Theorems.CompactParacompactProfiles

/-!
# Paracompactness profiles of ultrafilter bridge trees

This file settles paracompactness on the existing normal bridge trees (`Point`, `Plank`) and adds
the three remaining Hausdorff normal bridge-tree profiles needed for the 30-property classification
in ZFC:

* `ClosedOrdinal` (`BiconnectedBridgeTree (OnePoint OmegaOne)`): $T_5^*$, not $T_6^*$, paracompact.
* `BingH` (`BiconnectedBridgeTree BingExampleH.Space`): $T_6^*$, not metrizable, not paracompact.
* `PlankOrdinal` (`BiconnectedBridgeTree (CompactPlank ⊕ OmegaOne)`): $T_4^*$, not $T_5^*$,
  not paracompact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.BridgeProfiles

attribute [local instance] BiconnectedBridgeTree.t1Space BiconnectedBridgeTree.regularSpace
  BiconnectedBridgeTree.biconnectedSpace BiconnectedBridgeTree.functionallyHausdorffSpace
  BiconnectedBridgeTree.completelyRegularSpace BiconnectedBridgeTree.normalSpace
  BiconnectedBridgeTree.completelyNormalSpace BiconnectedBridgeTree.countablyMetacompactSpace

private theorem not_paracompactSpace_omegaOne : ¬ParacompactSpace OmegaOne := fun _ ↦
  OmegaOne.not_compactSpace compactSpace_of_paracompactSpace_of_countablyCompactSpace

private theorem not_paracompactSpace_bingH : ¬ParacompactSpace BingExampleH.Space := fun _ ↦
  BingExampleH.not_metacompactSpace inferInstance

private instance : TotallyDisconnectedSpace (OnePoint OmegaOne) := by
  let : TotallySeparatedSpace (OnePoint OmegaOne) :=
    (Homeomorph.totallySeparatedSpace_iff (onePointHomeomorphWithTop OmegaOne)).2
      totallySeparatedSpace_of_wellFoundedLT
  infer_instance

private instance : TotallyDisconnectedSpace BingExampleH.Space := inferInstance

private instance : CompletelyNormalSpace (OnePoint OmegaOne) :=
  (Homeomorph.completelyNormalSpace_iff OmegaOnePlusOne.homeomorphWithTop).mpr inferInstance

private instance : CountablyMetacompactSpace BingExampleH.Space :=
  countablyMetacompactSpace_of_closed_gdelta fun _ hs ↦ PerfectlyNormalSpace.closed_gdelta hs

/-! ### Paracompactness on existing bridge trees -/

/-- The bridge tree over a point is paracompact. -/
theorem Point.paracompactSpace : ParacompactSpace Point :=
  BiconnectedBridgeTree.paracompactSpace

/-- The bridge tree over the compact Tychonoff plank is paracompact. -/
theorem Plank.paracompactSpace : ParacompactSpace Plank :=
  BiconnectedBridgeTree.paracompactSpace

/-! ### Bridge tree over `[0, ω₁]` -/

/-- The bridge tree over the closed ordinal space `[0, ω₁]`. -/
abbrev ClosedOrdinal := BiconnectedBridgeTree (OnePoint OmegaOne)

namespace ClosedOrdinal

/-- The tree is Hausdorff. -/
theorem t2Space : T2Space ClosedOrdinal :=
  inferInstance

/-- The tree is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace ClosedOrdinal :=
  inferInstance

/-- No single point disperses the tree. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint ClosedOrdinal :=
  BiconnectedBridgeTree.not_hasDispersionPoint

/-- Two apexes are distinguished by a continuous real function. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace ClosedOrdinal :=
  BiconnectedBridgeTree.not_stronglyConnectedSpace

/-- The tree is hereditarily normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace ClosedOrdinal :=
  inferInstance

/-- The open subspace `ω₁` of `[0, ω₁]` obstructs perfect normality. -/
theorem not_perfectlyNormalSpace : ¬PerfectlyNormalSpace ClosedOrdinal := by
  intro _
  have h1 : PerfectlyNormalSpace (OnePoint OmegaOne) :=
    (BiconnectedBridgeTree.isClosedEmbedding_base
      (B := OnePoint OmegaOne)).isInducing.perfectlyNormalSpace
  have h2 : PerfectlyNormalSpace OmegaOne :=
    (OnePoint.isOpenEmbedding_coe (X := OmegaOne)).isInducing.perfectlyNormalSpace
  exact OmegaOne.not_perfectlyNormalSpace h2

/-- Every countable open cover has a point-finite open refinement. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace ClosedOrdinal :=
  inferInstance

/-- The compact seed `[0, ω₁]` yields a paracompact bridge tree. -/
theorem paracompactSpace : ParacompactSpace ClosedOrdinal :=
  BiconnectedBridgeTree.paracompactSpace

end ClosedOrdinal

/-! ### Bridge tree over Bing's Example H -/

/-- The bridge tree over Bing's Example H. -/
abbrev BingH := BiconnectedBridgeTree BingExampleH.Space

namespace BingH

/-- The tree is Hausdorff. -/
theorem t2Space : T2Space BingH :=
  inferInstance

/-- The tree is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace BingH :=
  inferInstance

/-- No single point disperses the tree. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint BingH :=
  BiconnectedBridgeTree.not_hasDispersionPoint

/-- Two apexes are distinguished by a continuous real function. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace BingH :=
  BiconnectedBridgeTree.not_stronglyConnectedSpace

/-- The tree is perfectly normal. -/
theorem perfectlyNormalSpace : PerfectlyNormalSpace BingH :=
  ⟨fun {_} hs ↦ BiconnectedBridgeTree.closed_gdelta hs⟩

/-- The embedded bridge obstructs metrizability. -/
theorem not_metrizableSpace : ¬MetrizableSpace BingH :=
  BiconnectedBridgeTree.not_metrizableSpace

/-- Every countable open cover has a point-finite open refinement. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace BingH :=
  inferInstance

/-- The closed copy of Bing's Example H obstructs paracompactness. -/
theorem not_paracompactSpace : ¬ParacompactSpace BingH :=
  BiconnectedBridgeTree.not_paracompactSpace_of_not not_paracompactSpace_bingH

end BingH

/-! ### Bridge tree over the Tychonoff plank plus `ω₁` -/

private instance : TotallyDisconnectedSpace (OnePoint OmegaOne × OnePoint ℕ) := by
  let : TotallySeparatedSpace (OnePoint OmegaOne) :=
    (Homeomorph.totallySeparatedSpace_iff (onePointHomeomorphWithTop OmegaOne)).2
      totallySeparatedSpace_of_wellFoundedLT
  let : TotallySeparatedSpace (OnePoint ℕ) :=
    (Homeomorph.totallySeparatedSpace_iff (onePointHomeomorphWithTop ℕ)).2
      totallySeparatedSpace_of_wellFoundedLT
  infer_instance

/-- The bridge tree over the disjoint sum of the compact Tychonoff plank and `ω₁`. -/
abbrev PlankOrdinal := BiconnectedBridgeTree ((OnePoint OmegaOne × OnePoint ℕ) ⊕ OmegaOne)

namespace PlankOrdinal

/-- The tree is Hausdorff. -/
theorem t2Space : T2Space PlankOrdinal :=
  inferInstance

/-- The tree is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace PlankOrdinal :=
  inferInstance

/-- No single point disperses the tree. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint PlankOrdinal :=
  BiconnectedBridgeTree.not_hasDispersionPoint

/-- Two apexes are distinguished by a continuous real function. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace PlankOrdinal :=
  BiconnectedBridgeTree.not_stronglyConnectedSpace

/-- The tree is normal. -/
theorem normalSpace : NormalSpace PlankOrdinal :=
  inferInstance

/-- The compact plank summand contains a nonnormal subspace. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace PlankOrdinal := by
  intro _
  have h := (BiconnectedBridgeTree.isClosedEmbedding_base
    (B := (OnePoint OmegaOne × OnePoint ℕ) ⊕ OmegaOne)).comp IsClosedEmbedding.inl
  exact TychonoffPlank.not_completelyNormalSpace_onePoint h.isInducing.completelyNormalSpace

/-- Every countable open cover has a point-finite open refinement. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace PlankOrdinal :=
  inferInstance

/-- The closed `ω₁` summand obstructs paracompactness. -/
theorem not_paracompactSpace : ¬ParacompactSpace PlankOrdinal := by
  intro _
  have h := (BiconnectedBridgeTree.isClosedEmbedding_base
    (B := (OnePoint OmegaOne × OnePoint ℕ) ⊕ OmegaOne)).comp IsClosedEmbedding.inr
  exact not_paracompactSpace_omegaOne h.paracompactSpace

end PlankOrdinal

end TopologyByExample.BridgeProfiles
