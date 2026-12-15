/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.BiconnectedBridgeTree
public import LeanPool.TopologyByExample.Theorems.BiconnectedBridgeTreeNonmetric
public import LeanPool.TopologyByExample.Theorems.BiconnectedBridgeTreeRegularity
public import LeanPool.TopologyByExample.Theorems.BiconnectedBridgeCover
public import LeanPool.TopologyByExample.Theorems.BiconnectedBridgeTransfersSeparation
public import LeanPool.TopologyByExample.Spaces.BaloghSpaces
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffCorkscrew
public import LeanPool.TopologyByExample.Spaces.TychonoffPlank
public import LeanPool.TopologyByExample.Theorems.DeletedTychonoffCountablyMetacompact
public import LeanPool.TopologyByExample.Theorems.SumCountablyMetacompact
public import LeanPool.TopologyByExample.Operators.Sum

/-!
# Biconnected bridge trees over classical spaces

The seed embeds as a closed subspace. Choosing a corkscrew, a plank, an ordinal, or a point
gives the indicated separation properties. Adding Balogh's Dowker space as a clopen
summand of a seed forces the resulting tree to fail countable metacompactness.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.BridgeProfiles

private abbrev CompactPlank := OnePoint OmegaOne × OnePoint ℕ

private instance : TotallyDisconnectedSpace CompactPlank := by
  let : TotallySeparatedSpace (OnePoint OmegaOne) :=
    (Homeomorph.totallySeparatedSpace_iff (onePointHomeomorphWithTop OmegaOne)).2
      totallySeparatedSpace_of_wellFoundedLT
  let : TotallySeparatedSpace (OnePoint ℕ) :=
    (Homeomorph.totallySeparatedSpace_iff (onePointHomeomorphWithTop ℕ)).2
      totallySeparatedSpace_of_wellFoundedLT
  infer_instance

attribute [local instance] TychonoffCorkscrew.scatteredSpace
  DeletedTychonoffCorkscrew.totallySeparatedSpace TychonoffCorkscrew.countablyMetacompactSpace
  DeletedTychonoffCorkscrew.countablyMetacompactSpace
  DeletedTychonoffPlank.countablyMetacompactSpace

private instance : CompletelyRegularSpace DeletedTychonoffPlank :=
  completelyRegularSpace_of_regularSpace_of_weaklyLocallyCompactSpace

attribute [local instance] BiconnectedBridgeTree.t1Space BiconnectedBridgeTree.regularSpace
  BiconnectedBridgeTree.biconnectedSpace BiconnectedBridgeTree.functionallyHausdorffSpace
  BiconnectedBridgeTree.completelyRegularSpace BiconnectedBridgeTree.normalSpace
  BiconnectedBridgeTree.completelyNormalSpace BiconnectedBridgeTree.countablyMetacompactSpace

private theorem not_countablyMetacompact_of_balogh (B : Type) [TopologicalSpace B] :
    ¬CountablyMetacompactSpace (BiconnectedBridgeTree (B ⊕ Balogh.Space)) := by
  intro _
  have hs := (BiconnectedBridgeTree.isClosedEmbedding_base
    (B := B ⊕ Balogh.Space)).countablyMetacompactSpace
  exact Balogh.not_countablyMetacompactSpace (countablyMetacompactSpace_sum_iff.mp hs).2

private theorem leftSeedEmbedding (B : Type) [TopologicalSpace B] :
    IsClosedEmbedding (BiconnectedBridgeTree.base (B := B ⊕ Balogh.Space) ∘ Sum.inl) :=
  BiconnectedBridgeTree.isClosedEmbedding_base.comp IsClosedEmbedding.inl

/-- The bridge tree over the Tychonoff corkscrew and Balogh’s Dowker space. -/
abbrev CorkscrewBalogh := BiconnectedBridgeTree (TychonoffCorkscrew.Space ⊕ Balogh.Space)

namespace CorkscrewBalogh

/-- The tree is Hausdorff. -/
theorem t2Space : T2Space CorkscrewBalogh :=
  inferInstance

/-- The tree is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace CorkscrewBalogh :=
  inferInstance

/-- No single point disperses the tree. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint CorkscrewBalogh :=
  BiconnectedBridgeTree.not_hasDispersionPoint

/-- Two apexes are distinguished by a continuous real function. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace CorkscrewBalogh :=
  BiconnectedBridgeTree.not_stronglyConnectedSpace

/-- The tree is regular. -/
theorem regularSpace : RegularSpace CorkscrewBalogh :=
  inferInstance

/-- Two seed points agree under every continuous real-valued function. -/
theorem not_functionallyHausdorffSpace : ¬FunctionallyHausdorffSpace CorkscrewBalogh := by
  intro _
  have h := leftSeedEmbedding TychonoffCorkscrew.Space
  exact TychonoffCorkscrew.not_functionallyHausdorffSpace
    (FunctionallyHausdorffSpace.of_injective_continuous h.injective h.continuous)

/-- A closed copy of Balogh’s Dowker space obstructs countable metacompactness. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace CorkscrewBalogh :=
  not_countablyMetacompact_of_balogh _

end CorkscrewBalogh

/-- The bridge tree over the Tychonoff corkscrew. -/
abbrev Corkscrew := BiconnectedBridgeTree TychonoffCorkscrew.Space

namespace Corkscrew

/-- The tree is Hausdorff. -/
theorem t2Space : T2Space Corkscrew :=
  inferInstance

/-- The tree is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace Corkscrew :=
  inferInstance

/-- No single point disperses the tree. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint Corkscrew :=
  BiconnectedBridgeTree.not_hasDispersionPoint

/-- Two apexes are distinguished by a continuous real function. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace Corkscrew :=
  BiconnectedBridgeTree.not_stronglyConnectedSpace

/-- The tree is regular. -/
theorem regularSpace : RegularSpace Corkscrew :=
  inferInstance

/-- Two seed points agree under every continuous real-valued function. -/
theorem not_functionallyHausdorffSpace : ¬FunctionallyHausdorffSpace Corkscrew := by
  intro _
  have h := BiconnectedBridgeTree.isClosedEmbedding_base (B := TychonoffCorkscrew.Space)
  exact TychonoffCorkscrew.not_functionallyHausdorffSpace
    (FunctionallyHausdorffSpace.of_injective_continuous h.injective h.continuous)

/-- Every countable open cover has a point-finite open refinement. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace Corkscrew :=
  inferInstance

end Corkscrew

/-- The bridge tree over the deleted corkscrew and Balogh’s Dowker space. -/
abbrev DeletedCorkscrewBalogh :=
  BiconnectedBridgeTree (DeletedTychonoffCorkscrew.Space ⊕ Balogh.Space)

namespace DeletedCorkscrewBalogh

/-- The tree is Hausdorff. -/
theorem t2Space : T2Space DeletedCorkscrewBalogh :=
  inferInstance

/-- The tree is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace DeletedCorkscrewBalogh :=
  inferInstance

/-- No single point disperses the tree. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint DeletedCorkscrewBalogh :=
  BiconnectedBridgeTree.not_hasDispersionPoint

/-- Two apexes are distinguished by a continuous real function. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace DeletedCorkscrewBalogh :=
  BiconnectedBridgeTree.not_stronglyConnectedSpace

/-- The tree is regular. -/
theorem regularSpace : RegularSpace DeletedCorkscrewBalogh :=
  inferInstance

/-- Continuous real functions separate points. -/
theorem functionallyHausdorffSpace : FunctionallyHausdorffSpace DeletedCorkscrewBalogh :=
  inferInstance

/-- The embedded deleted corkscrew obstructs complete regularity. -/
theorem not_completelyRegularSpace : ¬CompletelyRegularSpace DeletedCorkscrewBalogh := by
  intro _
  have h := leftSeedEmbedding DeletedTychonoffCorkscrew.Space
  exact DeletedTychonoffCorkscrew.not_completelyRegularSpace
    (h.isInducing.completelyRegularSpace)

/-- A closed copy of Balogh’s Dowker space obstructs countable metacompactness. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace DeletedCorkscrewBalogh :=
  not_countablyMetacompact_of_balogh _

end DeletedCorkscrewBalogh

/-- The bridge tree over the deleted corkscrew. -/
abbrev DeletedCorkscrew := BiconnectedBridgeTree DeletedTychonoffCorkscrew.Space

namespace DeletedCorkscrew

/-- The tree is Hausdorff. -/
theorem t2Space : T2Space DeletedCorkscrew :=
  inferInstance

/-- The tree is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace DeletedCorkscrew :=
  inferInstance

/-- No single point disperses the tree. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint DeletedCorkscrew :=
  BiconnectedBridgeTree.not_hasDispersionPoint

/-- Two apexes are distinguished by a continuous real function. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace DeletedCorkscrew :=
  BiconnectedBridgeTree.not_stronglyConnectedSpace

/-- The tree is regular. -/
theorem regularSpace : RegularSpace DeletedCorkscrew :=
  inferInstance

/-- Continuous real functions separate points. -/
theorem functionallyHausdorffSpace : FunctionallyHausdorffSpace DeletedCorkscrew :=
  inferInstance

/-- The embedded deleted corkscrew obstructs complete regularity. -/
theorem not_completelyRegularSpace : ¬CompletelyRegularSpace DeletedCorkscrew := by
  intro _
  have h := BiconnectedBridgeTree.isClosedEmbedding_base (B := DeletedTychonoffCorkscrew.Space)
  exact DeletedTychonoffCorkscrew.not_completelyRegularSpace
    (h.isInducing.completelyRegularSpace)

/-- Every countable open cover has a point-finite open refinement. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace DeletedCorkscrew :=
  inferInstance

end DeletedCorkscrew

/-- The bridge tree over the deleted plank and Balogh’s Dowker space. -/
abbrev DeletedPlankBalogh := BiconnectedBridgeTree (DeletedTychonoffPlank ⊕ Balogh.Space)

namespace DeletedPlankBalogh

/-- The tree is Hausdorff. -/
theorem t2Space : T2Space DeletedPlankBalogh :=
  inferInstance

/-- The tree is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace DeletedPlankBalogh :=
  inferInstance

/-- No single point disperses the tree. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint DeletedPlankBalogh :=
  BiconnectedBridgeTree.not_hasDispersionPoint

/-- Two apexes are distinguished by a continuous real function. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace DeletedPlankBalogh :=
  BiconnectedBridgeTree.not_stronglyConnectedSpace

/-- The tree is completely regular. -/
theorem completelyRegularSpace : CompletelyRegularSpace DeletedPlankBalogh :=
  inferInstance

/-- The closed deleted plank obstructs normality. -/
theorem not_normalSpace : ¬NormalSpace DeletedPlankBalogh := by
  intro _
  have h := leftSeedEmbedding DeletedTychonoffPlank
  exact DeletedTychonoffPlank.not_normalSpace
    (h.normalSpace)

/-- A closed copy of Balogh’s Dowker space obstructs countable metacompactness. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace DeletedPlankBalogh :=
  not_countablyMetacompact_of_balogh _

end DeletedPlankBalogh

/-- The bridge tree over the deleted Tychonoff plank. -/
abbrev DeletedPlank := BiconnectedBridgeTree DeletedTychonoffPlank

namespace DeletedPlank

/-- The tree is Hausdorff. -/
theorem t2Space : T2Space DeletedPlank :=
  inferInstance

/-- The tree is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace DeletedPlank :=
  inferInstance

/-- No single point disperses the tree. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint DeletedPlank :=
  BiconnectedBridgeTree.not_hasDispersionPoint

/-- Two apexes are distinguished by a continuous real function. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace DeletedPlank :=
  BiconnectedBridgeTree.not_stronglyConnectedSpace

/-- The tree is completely regular. -/
theorem completelyRegularSpace : CompletelyRegularSpace DeletedPlank :=
  inferInstance

/-- The closed deleted plank obstructs normality. -/
theorem not_normalSpace : ¬NormalSpace DeletedPlank := by
  intro _
  have h := BiconnectedBridgeTree.isClosedEmbedding_base (B := DeletedTychonoffPlank)
  exact DeletedTychonoffPlank.not_normalSpace
    (h.normalSpace)

/-- Every countable open cover has a point-finite open refinement. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace DeletedPlank :=
  inferInstance

end DeletedPlank

/-- The bridge tree over the compact plank and Balogh’s Dowker space. -/
abbrev PlankBalogh := BiconnectedBridgeTree ((OnePoint OmegaOne × OnePoint ℕ) ⊕ Balogh.Space)

namespace PlankBalogh

/-- The tree is Hausdorff. -/
theorem t2Space : T2Space PlankBalogh :=
  inferInstance

/-- The tree is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace PlankBalogh :=
  inferInstance

/-- No single point disperses the tree. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint PlankBalogh :=
  BiconnectedBridgeTree.not_hasDispersionPoint

/-- Two apexes are distinguished by a continuous real function. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace PlankBalogh :=
  BiconnectedBridgeTree.not_stronglyConnectedSpace

/-- The tree is normal. -/
theorem normalSpace : NormalSpace PlankBalogh :=
  inferInstance

/-- The compact plank contains a nonnormal subspace. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace PlankBalogh := by
  intro _
  have h := leftSeedEmbedding (OnePoint OmegaOne × OnePoint ℕ)
  exact TychonoffPlank.not_completelyNormalSpace_onePoint
    (h.isInducing.completelyNormalSpace)

/-- A closed copy of Balogh’s Dowker space obstructs countable metacompactness. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace PlankBalogh :=
  not_countablyMetacompact_of_balogh _

end PlankBalogh

/-- The bridge tree over the compact Tychonoff plank. -/
abbrev Plank := BiconnectedBridgeTree (OnePoint OmegaOne × OnePoint ℕ)

namespace Plank

/-- The tree is Hausdorff. -/
theorem t2Space : T2Space Plank :=
  inferInstance

/-- The tree is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace Plank :=
  inferInstance

/-- No single point disperses the tree. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint Plank :=
  BiconnectedBridgeTree.not_hasDispersionPoint

/-- Two apexes are distinguished by a continuous real function. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace Plank :=
  BiconnectedBridgeTree.not_stronglyConnectedSpace

/-- The tree is normal. -/
theorem normalSpace : NormalSpace Plank :=
  inferInstance

/-- The compact plank contains a nonnormal subspace. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace Plank := by
  intro _
  have h := BiconnectedBridgeTree.isClosedEmbedding_base (B := OnePoint OmegaOne × OnePoint ℕ)
  exact TychonoffPlank.not_completelyNormalSpace_onePoint
    (h.isInducing.completelyNormalSpace)

/-- Every countable open cover has a point-finite open refinement. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace Plank :=
  inferInstance

end Plank

/-- The bridge tree over Balogh’s Dowker space. -/
abbrev BaloghOnly := BiconnectedBridgeTree Balogh.Space

namespace BaloghOnly

/-- The tree is Hausdorff. -/
theorem t2Space : T2Space BaloghOnly :=
  inferInstance

/-- The tree is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace BaloghOnly :=
  inferInstance

/-- No single point disperses the tree. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint BaloghOnly :=
  BiconnectedBridgeTree.not_hasDispersionPoint

/-- Two apexes are distinguished by a continuous real function. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace BaloghOnly :=
  BiconnectedBridgeTree.not_stronglyConnectedSpace

/-- The tree is hereditarily normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace BaloghOnly :=
  inferInstance

/-- Perfect normality would make the closed Dowker seed countably metacompact. -/
theorem not_perfectlyNormalSpace : ¬PerfectlyNormalSpace BaloghOnly := by
  intro _
  let : CountablyMetacompactSpace BaloghOnly :=
    countablyMetacompactSpace_of_closed_gdelta fun _ hs ↦ PerfectlyNormalSpace.closed_gdelta hs
  exact Balogh.not_countablyMetacompactSpace
    (BiconnectedBridgeTree.isClosedEmbedding_base (B := Balogh.Space)).countablyMetacompactSpace

/-- A closed copy of Balogh’s Dowker space obstructs countable metacompactness. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace BaloghOnly :=
  fun _ ↦ Balogh.not_countablyMetacompactSpace
    (BiconnectedBridgeTree.isClosedEmbedding_base (B := Balogh.Space)).countablyMetacompactSpace

end BaloghOnly

/-- The bridge tree over the first uncountable ordinal. -/
abbrev OrdinalSeed := BiconnectedBridgeTree OmegaOne

namespace OrdinalSeed

/-- The tree is Hausdorff. -/
theorem t2Space : T2Space OrdinalSeed :=
  inferInstance

/-- The tree is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace OrdinalSeed :=
  inferInstance

/-- No single point disperses the tree. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint OrdinalSeed :=
  BiconnectedBridgeTree.not_hasDispersionPoint

/-- Two apexes are distinguished by a continuous real function. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace OrdinalSeed :=
  BiconnectedBridgeTree.not_stronglyConnectedSpace

/-- The tree is hereditarily normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace OrdinalSeed :=
  inferInstance

/-- The ordinal seed obstructs perfect normality. -/
theorem not_perfectlyNormalSpace : ¬PerfectlyNormalSpace OrdinalSeed := by
  intro _
  have h := BiconnectedBridgeTree.isClosedEmbedding_base (B := OmegaOne)
  exact OmegaOne.not_perfectlyNormalSpace
    (h.isInducing.perfectlyNormalSpace)

/-- Every countable open cover has a point-finite open refinement. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace OrdinalSeed :=
  inferInstance

/-- The tree is not paracompact: the seed `ω₁` is a closed subspace, and it is countably
compact but not compact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OrdinalSeed := fun _ ↦
  let _ : ParacompactSpace OmegaOne :=
    (BiconnectedBridgeTree.isClosedEmbedding_base (B := OmegaOne)).paracompactSpace
  OmegaOne.not_compactSpace compactSpace_of_paracompactSpace_of_countablyCompactSpace

end OrdinalSeed

/-- The bridge tree over a singleton. -/
abbrev Point := BiconnectedBridgeTree Unit

namespace Point

/-- The tree is Hausdorff. -/
theorem t2Space : T2Space Point :=
  inferInstance

/-- The tree is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace Point :=
  inferInstance

/-- No single point disperses the tree. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint Point :=
  BiconnectedBridgeTree.not_hasDispersionPoint

/-- Two apexes are distinguished by a continuous real function. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace Point :=
  BiconnectedBridgeTree.not_stronglyConnectedSpace

/-- The tree is perfectly normal. -/
theorem perfectlyNormalSpace : PerfectlyNormalSpace Point :=
  ⟨fun {_} hs ↦ BiconnectedBridgeTree.closed_gdelta hs⟩

/-- The embedded bridge obstructs metrizability. -/
theorem not_metrizableSpace : ¬MetrizableSpace Point :=
  BiconnectedBridgeTree.not_metrizableSpace

/-- Every countable open cover has a point-finite open refinement. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace Point :=
  inferInstance

end Point

end TopologyByExample.BridgeProfiles
