/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Theorems.NormalCountablyMetacompact
public import LeanPool.TopologyByExample.Theorems.PSpaces
public import LeanPool.TopologyByExample.Theorems.CorkscrewDispersionTreeSeparation

/-!
# Tychonoff corkscrew dispersion tree over the irregular lattice and Rudin's Dowker space

Applying `TopologyByExample.CorkscrewDispersionTree` to the disjoint sum
`IrregularLattice ⊕ RudinDowker.Space` yields a ZFC example of a nontrivial, Urysohn, non-regular,
strongly connected space with a dispersion point that is not countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Topology TopologicalSpace

namespace TopologyByExample

/-- The Tychonoff corkscrew dispersion tree over `IrregularLattice ⊕ RudinDowker.Space`. -/
abbrev S1ClusterCUrysohnNonRegNonCM : Type :=
  CorkscrewDispersionTree (IrregularLattice ⊕ RudinDowker.Space)

namespace S1ClusterCUrysohnNonRegNonCM

/-- `S1ClusterCUrysohnNonRegNonCM` is nonempty. -/
theorem nonempty : Nonempty S1ClusterCUrysohnNonRegNonCM := inferInstance

/-- `S1ClusterCUrysohnNonRegNonCM` is nontrivial. -/
theorem nontrivial : Nontrivial S1ClusterCUrysohnNonRegNonCM := by
  have : Nonempty (IrregularLattice ⊕ RudinDowker.Space) := ⟨.inl .corner⟩
  exact inferInstance

/-- `S1ClusterCUrysohnNonRegNonCM` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton S1ClusterCUrysohnNonRegNonCM :=
  not_subsingleton_iff_nontrivial.mpr nontrivial

/-- `S1ClusterCUrysohnNonRegNonCM` is Urysohn. -/
theorem t25Space : T25Space S1ClusterCUrysohnNonRegNonCM := by
  have : T25Space (IrregularLattice ⊕ RudinDowker.Space) := S1ClusterCTree.t25Space_sum
  exact S1ClusterCTree.t25Space_of_t25Space

/-- `S1ClusterCUrysohnNonRegNonCM` is not regular, since `IrregularLattice` embeds into stage `0`
and is not semiregular. -/
theorem not_regularSpace : ¬RegularSpace S1ClusterCUrysohnNonRegNonCM := by
  refine S1ClusterCTree.not_regularSpace_of_not fun _ ↦ ?_
  have : RegularSpace IrregularLattice :=
    (IsOpenEmbedding.inl (X := IrregularLattice) (Y := RudinDowker.Space)).isInducing.regularSpace
  exact IrregularLattice.not_semiregularSpace inferInstance

/-- `S1ClusterCUrysohnNonRegNonCM` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace S1ClusterCUrysohnNonRegNonCM :=
  CorkscrewDispersionTree.stronglyConnectedSpace

/-- `S1ClusterCUrysohnNonRegNonCM` has `.apex` as a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint S1ClusterCUrysohnNonRegNonCM := by
  have : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  have : TotallyDisconnectedSpace (IrregularLattice ⊕ RudinDowker.Space) :=
    S1ClusterCTree.totallyDisconnectedSpace_sum
  exact S1ClusterCTree.hasDispersionPoint_of_totallyDisconnected

/-- `S1ClusterCUrysohnNonRegNonCM` is not countably metacompact, since Rudin's Dowker space embeds
as a closed subspace. -/
theorem not_countablyMetacompactSpace :
    ¬CountablyMetacompactSpace S1ClusterCUrysohnNonRegNonCM := by
  refine CorkscrewDispersionTree.not_countablyMetacompactSpace_of_not fun _ ↦ ?_
  have : CountablyMetacompactSpace RudinDowker.Space :=
    (IsClosedEmbedding.inr (X := IrregularLattice)
      (Y := RudinDowker.Space)).countablyMetacompactSpace
  exact RudinDowker.not_countablyParacompactSpace
    countablyParacompactSpace_of_normal_countablyMetacompact

end S1ClusterCUrysohnNonRegNonCM

end TopologyByExample
