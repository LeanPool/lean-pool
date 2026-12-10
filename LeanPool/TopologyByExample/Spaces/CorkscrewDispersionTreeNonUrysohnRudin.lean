/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.NonUrysohn
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Theorems.NormalCountablyMetacompact
public import LeanPool.TopologyByExample.Theorems.PSpaces
public import LeanPool.TopologyByExample.Theorems.CorkscrewDispersionTreeSeparation

/-!
# Tychonoff corkscrew dispersion tree over the non-Urysohn space and Rudin's Dowker space

Applying `TopologyByExample.CorkscrewDispersionTree` to the disjoint sum
`NonUrysohn ⊕ RudinDowker.Space` yields a ZFC example of a nontrivial, Hausdorff, non-Urysohn,
strongly connected space with a dispersion point that is not countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Topology TopologicalSpace

namespace TopologyByExample

/-- The Tychonoff corkscrew dispersion tree over `NonUrysohn ⊕ RudinDowker.Space`. -/
abbrev S1ClusterCT2NonUrysohnNonCM : Type :=
  CorkscrewDispersionTree (NonUrysohn ⊕ RudinDowker.Space)

namespace S1ClusterCT2NonUrysohnNonCM

/-- `S1ClusterCT2NonUrysohnNonCM` is nonempty. -/
theorem nonempty : Nonempty S1ClusterCT2NonUrysohnNonCM := inferInstance

/-- `S1ClusterCT2NonUrysohnNonCM` is nontrivial. -/
theorem nontrivial : Nontrivial S1ClusterCT2NonUrysohnNonCM := by
  have : Nonempty (NonUrysohn ⊕ RudinDowker.Space) := ⟨.inl (.pole false)⟩
  exact inferInstance

/-- `S1ClusterCT2NonUrysohnNonCM` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton S1ClusterCT2NonUrysohnNonCM :=
  not_subsingleton_iff_nontrivial.mpr nontrivial

/-- `S1ClusterCT2NonUrysohnNonCM` is Hausdorff. -/
theorem t2Space : T2Space S1ClusterCT2NonUrysohnNonCM :=
  S1ClusterCTree.t2Space_of_t2Space

/-- `S1ClusterCT2NonUrysohnNonCM` is not Urysohn, since `NonUrysohn` embeds into stage `0`. -/
theorem not_t25Space : ¬T25Space S1ClusterCT2NonUrysohnNonCM := by
  refine S1ClusterCTree.not_t25Space_of_not fun _ ↦ ?_
  exact NonUrysohn.not_t25Space
    (S1ClusterCTree.t25Space_of_injective_continuous
      (f := (Sum.inl : NonUrysohn → NonUrysohn ⊕ RudinDowker.Space))
      Sum.inl_injective continuous_inl)

/-- `S1ClusterCT2NonUrysohnNonCM` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace S1ClusterCT2NonUrysohnNonCM :=
  CorkscrewDispersionTree.stronglyConnectedSpace

/-- `S1ClusterCT2NonUrysohnNonCM` has `.apex` as a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint S1ClusterCT2NonUrysohnNonCM := by
  have : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  have : TotallyDisconnectedSpace (NonUrysohn ⊕ RudinDowker.Space) :=
    S1ClusterCTree.totallyDisconnectedSpace_sum
  exact S1ClusterCTree.hasDispersionPoint_of_totallyDisconnected

/-- `S1ClusterCT2NonUrysohnNonCM` is not countably metacompact, since Rudin's Dowker space embeds
as a closed subspace. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace S1ClusterCT2NonUrysohnNonCM := by
  refine CorkscrewDispersionTree.not_countablyMetacompactSpace_of_not fun _ ↦ ?_
  have : CountablyMetacompactSpace RudinDowker.Space :=
    (IsClosedEmbedding.inr (X := NonUrysohn) (Y := RudinDowker.Space)).countablyMetacompactSpace
  exact RudinDowker.not_countablyParacompactSpace
    countablyParacompactSpace_of_normal_countablyMetacompact

end S1ClusterCT2NonUrysohnNonCM

end TopologyByExample
